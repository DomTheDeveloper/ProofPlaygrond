#!/usr/bin/env python3
"""Render paper.tex with Pandoc 3.1.11.1 and typst-python 0.15.2.

The transformations retain LaTeX section/theorem numbering and explicit
bibliography links that Pandoc's default LaTeX-to-Typst path does not preserve.
Requires `pandoc` on PATH and `pip install typst==0.15.2`.
"""
from __future__ import annotations

import json
import re
import subprocess
import tempfile
from pathlib import Path

import typst

HERE = Path(__file__).resolve().parent


def pandoc(text: str, source: str, target: str, *args: str) -> str:
    result = subprocess.run(
        ["pandoc", "-f", source, "-t", target, *args],
        input=text, text=True, capture_output=True, check=True,
    )
    if result.stderr.strip():
        raise RuntimeError(result.stderr.strip())
    return result.stdout


def walk(node, fn):
    if isinstance(node, list):
        return [walk(value, fn) for value in node]
    if isinstance(node, dict):
        node = {key: walk(value, fn) for key, value in node.items()}
        return fn(node)
    return node


def text(value: str) -> dict:
    return {"t": "Str", "c": value}


def main() -> None:
    source = (HERE / "paper.tex").read_text()
    preamble = source.split(r"\begin{document}", 1)[0]
    bib = re.search(
        r"\\begin\{thebibliography\}\{[^}]+\}(.*?)\\end\{thebibliography\}",
        source, re.S,
    )
    if bib is None:
        raise ValueError("Missing bibliography")
    entries = re.findall(
        r"\\bibitem\{([^}]+)\}(.*?)(?=\\bibitem\{|\Z)", bib.group(1), re.S
    )
    references = {key: str(i) for i, (key, _) in enumerate(entries, 1)}
    source = source[:bib.start()] + source[bib.end():]
    doc = json.loads(pandoc(source, "latex", "json", "-s"))

    # Pandoc numbers theorem environments globally. The TeX source resets its
    # shared theorem/lemma counter by section; retain those exact numbers.
    section = subsection = theorem = 0
    labels = {}
    for block in doc["blocks"]:
        if block["t"] == "Header":
            level, attr, title = block["c"]
            if level == 1:
                section += 1
                subsection = theorem = 0
                number = "A" if section == 11 else str(section)
            else:
                subsection += 1
                number = f"{section}.{subsection}"
            labels[attr[0]] = number
            block["c"][2] = [text(number + "."), {"t": "Space"}, *title]
        elif block["t"] == "Div":
            attr, children = block["c"]
            if set(attr[1]) & {"lemma", "theorem"}:
                theorem += 1
                number = f"{section}.{theorem}"
                label = "Lemma" if "lemma" in attr[1] else "Theorem"
                children[0]["c"][0] = {"t": "Strong", "c": [text(f"{label} {number}")]}
                if attr[0]:
                    labels[attr[0]] = number

    def references_and_labels(node):
        if node.get("t") == "Cite":
            citations = node["c"][0]
            if len(citations) != 1:
                raise ValueError("This manuscript uses single-key citations")
            citation = citations[0]
            key = citation["citationId"]
            suffix = citation["citationSuffix"]
            display = [text("[" + references[key])]
            if suffix:
                display += [text(","), {"t": "Space"}, *suffix]
            display += [text("]")]
            return {"t": "Link", "c": [["", [], []], display, ["#ref-" + key, ""]]}
        if node.get("t") == "Link":
            target = node["c"][2][0]
            if target.startswith("#") and target[1:] in labels:
                node["c"][1] = [text(labels[target[1:]])]
        return node

    doc = walk(doc, references_and_labels)
    doc["blocks"].append({"t": "Header", "c": [1, ["references", [], []], [text("References")]]})
    for key, entry in entries:
        bibdoc = json.loads(pandoc(
            preamble + r"\begin{document}" + entry.strip() + r"\end{document}",
            "latex", "json", "-s",
        ))
        blocks = bibdoc["blocks"]
        blocks[0]["c"] = [text("[" + references[key] + "]"), {"t": "Space"}, *blocks[0]["c"]]
        doc["blocks"].append({"t": "Div", "c": [["ref-" + key, [], []], blocks]})

    rendered = pandoc(json.dumps(doc), "json", "typst", "-s")
    rendered = rendered.replace("margin: (x: 1.25in, y: 1.25in)", "margin: (x: 0.9in, y: 0.8in)")
    rendered = rendered.replace("font: (),", 'font: ("Libertinus Serif",),')
    rendered = rendered.replace("fontsize: 11pt,", "fontsize: 10.5pt,")
    rendered = rendered.replace("set par(justify: true)", "set par(justify: true, leading: 0.65em, spacing: 0.65em)")
    rendered = rendered.replace("#block(inset: 2em)", "#block(inset: (y: 0.7em))")
    rendered = rendered.replace("block(inset: 2em)", "block(inset: (x: 1em, y: 0.7em))")
    rendered = rendered.replace("#block(inset: 1em)", "#block(inset: 0.45em)")
    rendered = rendered.replace("~◻", "~#box(width: 0.45em, height: 0.45em, stroke: 0.5pt)")
    rendered = rendered.replace("\n= References\n", "\n#pagebreak()\n= References\n")
    styling = r'''
#show link: set text(fill: rgb("174a72"))
#show raw: set text(size: 8.5pt)
#show table: set text(size: 9pt)
#set table(stroke: 0.4pt + rgb("bec7d0"))
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 2): set text(size: 11.5pt)
'''
    rendered = rendered.replace("\n\n= 1.", styling + "\n\n= 1.", 1)
    # Long commit and SHA-256 strings are literal evidence, never shortened.
    rendered = re.sub(r"`([0-9a-f]{64})`", lambda m: '#text(size: 7.5pt)[`' + m[1] + '`]', rendered)
    with tempfile.TemporaryDirectory(prefix="bounded-recovery-paper-") as tmp:
        path = Path(tmp) / "paper.typ"
        path.write_text(rendered)
        try:
            typst.compile(str(path), output=str(HERE / "paper.pdf"), timestamp=1796212800)
        except typst.TypstError as exc:
            raise RuntimeError(exc.diagnostic) from exc
    print("Rendered", HERE / "paper.pdf")


if __name__ == "__main__":
    main()
