"""Generate IEEEtran LaTeX and its PDF from the matching Markdown manuscript."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parents[2] / "papers" / "sawtooth-regulator"
WEB = "https://github.com/DomTheDeveloper/math/tree/main/problems/rsa/"
PREAMBLE = r"""\documentclass[10pt,journal]{IEEEtran}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{amsmath,amssymb}
\usepackage[hidelinks,breaklinks]{hyperref}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\interdisplaylinepenalty=2500
\emergencystretch=1em
"""


def latex(text):
    result = subprocess.run(
        ["pandoc", "--from=markdown+tex_math_dollars-smart", "--to=latex", "--wrap=none"],
        input=text, text=True, capture_output=True, check=True,
    )
    return result.stdout.strip()


def build():
    document = (SOURCE / "paper.md").read_text()
    title, metadata, summary, main = document.split("\n\n", 3)
    author_line, research_date = metadata.splitlines()
    author = author_line.strip("* ")
    abstract = summary.removeprefix("**Abstract.** ")
    body = re.sub(r"^## ", "# ", main, flags=re.MULTILINE)
    body = re.sub(r"\]\(\.\./\.\./([^)]*)\)", lambda m: "](" + (WEB if m[1].endswith("/") else WEB.replace("/tree/", "/blob/")) + m[1] + ")", body)
    body = latex(body)
    body = re.sub(r"\\section\{References\}.*?\\begin\{enumerate\}\n(.*?)\\end\{enumerate\}",
                  make_references, body, count=1, flags=re.S)
    body = re.sub(r"\{\[\}(\d{1,2})\{\]\}", lambda m: r"\cite{work" + m[1] + "}", body)
    body = re.sub(r"(?<!\\)\[(\d{1,2})\]", lambda m: r"\cite{work" + m[1] + "}", body)
    tex = (PREAMBLE + "\\title{" + latex(title.removeprefix("# ")) + "}\n\\author{" + latex(author)
           + "\\thanks{" + latex(research_date.strip()) + ".}}\n\\date{}\n\\begin{document}\n\\maketitle\n\\begin{abstract}\n" + latex(abstract)
           + "\n\\end{abstract}\n\\begin{IEEEkeywords}computational number theory, integer factorization, "
           + "real quadratic fields, formal verification\\end{IEEEkeywords}\n" + body
           + "\n\\end{document}\n")
    (SOURCE / "paper.tex").write_text(tex)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1795910400", FORCE_SOURCE_DATE="1")
    with tempfile.TemporaryDirectory() as scratch:
        for _ in range(2):
            subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                            "-output-directory=" + scratch, "paper.tex"], cwd=SOURCE, env=env, check=True)
        shutil.copyfile(Path(scratch) / "paper.pdf", SOURCE / "paper.pdf")


def make_references(match):
    items = re.split(r"\\item\s+", match[1])[1:]
    return ("\\begin{thebibliography}{11}\n" + "\n".join(
        "\\bibitem{work" + str(i) + "}\n" + entry.strip() for i, entry in enumerate(items, 1))
        + "\n\\end{thebibliography}")


if __name__ == "__main__":
    build()

