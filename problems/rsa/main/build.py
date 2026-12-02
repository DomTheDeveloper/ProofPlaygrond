#!/usr/bin/env python3
"""Build the seven publication PDFs without running research computations."""
from pathlib import Path
import shutil
import subprocess
import sys

PAPERS = (
    "missing-digits",
    "product-hulls",
    "power-sum-fibers",
    "small-width-circuits",
    "full-period-barrier",
    "geometric-aggregation",
    "known-n-reversibility",
)


def main() -> int:
    root = Path(__file__).resolve().parent
    engine = shutil.which("pdflatex")
    if engine is None:
        print("pdflatex is required; install a TeX Live distribution.", file=sys.stderr)
        return 1
    for slug in PAPERS:
        directory = root / slug
        print(f"Building {slug}", flush=True)
        command = [engine, "-no-shell-escape", "-halt-on-error",
                   "-interaction=batchmode", "paper.tex"]
        for _ in range(2):
            result = subprocess.run(command, cwd=directory,
                                    stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            if result.returncode:
                print(result.stdout, file=sys.stderr)
                print(f"See {directory / 'paper.log'}", file=sys.stderr)
                return result.returncode
    print(f"All {len(PAPERS)} PDFs built successfully.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
