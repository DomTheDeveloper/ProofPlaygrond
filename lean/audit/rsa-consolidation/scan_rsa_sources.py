"""Inventory explicit Lean source tokens. This does not elaborate any module."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

# These are lexical markers, not conclusions about a declaration's dependencies.
MARKERS = {
    "sorry", "admit", "sorryAx", "axiom", "opaque", "unsafe",
    "native_decide", "trustCompiler", "ofReduce", "ofReduceBool",
}

# Match whole identifiers, including suffixed Lean names such as m' or h?.
TOKEN = re.compile(r"""--|/-|r(\#*)"|"|«|[\w][\w'?!]*""", re.UNICODE)
BLOCK = re.compile(r"/-|-/")
STRING = re.compile(r'\\.|"', re.DOTALL)


def markers(source):
    offset = 0
    line = 1
    while match := TOKEN.search(source, offset):
        value = match.group()
        line += source.count("\n", offset, match.start())
        end = match.end()
        if value == "--":
            end = source.find("\n", end)
            if end < 0:
                end = len(source)
        elif value == "/-":
            depth = 1
            for delimiter in BLOCK.finditer(source, end):
                depth += 1 if delimiter.group() == "/-" else -1
                if depth == 0:
                    end = delimiter.end()
                    break
            else:
                raise ValueError(f"unterminated block comment at line {line}")
        elif value == '"':
            for delimiter in STRING.finditer(source, end):
                if delimiter.group() == '"':
                    end = delimiter.end()
                    break
            else:
                raise ValueError(f"unterminated string at line {line}")
        elif match.group(1) is not None or value == "«":
            close = "»" if value == "«" else '"' + match.group(1)
            pos = source.find(close, end)
            if pos < 0:
                raise ValueError(f"unterminated quoted token at line {line}")
            end = pos + len(close)
        elif value in MARKERS:
            yield line, value
        line += source.count("\n", match.start(), end)
        offset = end


def inventory(root):
    root = root.resolve()
    counts = Counter({name: 0 for name in sorted(MARKERS)})
    aggregate = hashlib.sha256()
    distinct = set()
    findings = []
    files = sorted(root.rglob("*.lean"))
    for path in files:
        relative = path.relative_to(root).as_posix()
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        distinct.add(digest)
        aggregate.update(f"{digest}  {relative}\n".encode())
        hits = list(markers(data.decode("utf-8")))
        counts.update(token for _, token in hits)
        if hits:
            findings.append({"path": relative, "hits": hits})
    return {
        "scope": "all *.lean paths below supplied root, dereferencing file symlinks",
        "method": "lexical marker scan excluding comments and quoted strings and identifiers",
        "files": len(files), "distinct_sha256": len(distinct),
        "sorted_path_and_content_sha256": aggregate.hexdigest(),
        "marker_counts": counts, "findings": findings,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="RSA source or mirrored archive root")
    args = parser.parse_args()
    print(json.dumps(inventory(args.root), indent=2))
