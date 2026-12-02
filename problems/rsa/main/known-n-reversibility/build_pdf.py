#!/usr/bin/env python3
"""Render paper.tex through Pandoc native equations and local LibreOffice.

Requires pandoc, python-docx and LibreOffice. No network or research computations.
A conventional two-pass pdfLaTeX build is also supported by the source itself.
"""
from pathlib import Path
import argparse
import json
import re
import shutil
import subprocess
import tempfile

from docx import Document
from docx.shared import Pt, Inches, RGBColor
from docx.oxml import OxmlElement
from docx.oxml.ns import qn
from docx.enum.text import WD_ALIGN_PARAGRAPH


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--soffice", default=shutil.which("soffice") or shutil.which("libreoffice"))
    parser.add_argument("--pandoc", default=shutil.which("pandoc"))
    args = parser.parse_args()
    if not args.soffice or not args.pandoc:
        parser.error("Install Pandoc and LibreOffice, or provide --pandoc and --soffice.")

    root = Path(__file__).resolve().parent
    source = root / "paper.tex"
    tex = source.read_text()
    ast = json.loads(subprocess.check_output([args.pandoc, str(source), "-f", "latex", "-t", "json"]))
    bibliography = re.search(r"\\begin\{thebibliography\}\{[^}]*\}(.*?)\\end\{thebibliography\}", tex, re.S).group(1)
    items = re.findall(r"\\bibitem\{([^}]+)\}(.*?)(?=\\bibitem\{|\Z)", bibliography, re.S)
    numbers = {key: i for i, (key, _) in enumerate(items, start=1)}

    def transform(node):
        if isinstance(node, list):
            return [transform(x) for x in node]
        if not isinstance(node, dict):
            return node
        if node.get("t") == "Cite":
            ids = [numbers[c["citationId"]] for c in node["c"][0]]
            return {"t": "Str", "c": "[" + ", ".join(map(str, ids)) + "]"}
        if node.get("t") == "Math":
            # LibreOffice's OMML import mishandles scaled ceiling delimiters.
            # Ordinary delimiters preserve the exact formula and import cleanly.
            kind, formula = node["c"]
            for scaled, plain in [(r"\left\lceil", r"\lceil"),
                                  (r"\right\rceil", r"\rceil"),
                                  (r"\left\lfloor", r"\lfloor"),
                                  (r"\right\rfloor", r"\rfloor")]:
                formula = formula.replace(scaled, plain)
            return {"t": "Math", "c": [kind, formula]}
        if node.get("t") == "Str":
            return {**node, "c": node["c"].replace("◻", "□")}
        return {key: transform(value) for key, value in node.items()}

    ast = transform(ast)
    ast["blocks"] = [b for b in ast["blocks"]
                     if not (b["t"] == "Div" and "thebibliography" in b["c"][0][1])]
    ast["blocks"].append({"t": "Header", "c": [1, ["references", [], []], [{"t": "Str", "c": "References"}]]})
    for i, (_, entry) in enumerate(items, start=1):
        ref_ast = json.loads(subprocess.check_output([args.pandoc, "-f", "latex", "-t", "json"], input=entry.strip().encode()))
        for j, block in enumerate(ref_ast["blocks"]):
            if j == 0 and block["t"] in ["Para", "Plain"]:
                block["c"] = [{"t": "Str", "c": f"[{i}]"}, {"t": "Space"}] + block["c"]
            ast["blocks"].append(block)

    with tempfile.TemporaryDirectory(prefix="known-n-paper-") as staging:
        tmp = Path(staging)
        ast_path = tmp / "paper.json"
        ast_path.write_text(json.dumps(ast))
        docx_path = tmp / "paper.docx"
        subprocess.run([args.pandoc, str(ast_path), "-f", "json", "-t", "docx", "-s", "-o", str(docx_path)], check=True)
        doc = Document(docx_path)
        doc.core_properties.author = "Dom the Developer"
        doc.core_properties.last_modified_by = "Dom the Developer"
        doc.core_properties.title = "Knowing N: Exact Reversible Dynamics and the Missing Factor Selector"
        for section in doc.sections:
            section.header_distance = Inches(0.4)
            section.footer_distance = Inches(0.4)
            header = section.header.paragraphs[0]
            header.text = "KNOWING N: EXACT REVERSIBLE DYNAMICS"
            header.alignment = WD_ALIGN_PARAGRAPH.RIGHT
            for run in header.runs:
                run.font.name = "Liberation Sans"
                run.font.size = Pt(8)
                run.font.color.rgb = RGBColor.from_string("6A7480")
            footer = section.footer.paragraphs[0]
            footer.alignment = WD_ALIGN_PARAGRAPH.CENTER
            run = footer.add_run()
            field = OxmlElement("w:fldSimple")
            field.set(qn("w:instr"), "PAGE")
            run._r.addnext(field)

        in_references = False
        for index, paragraph in enumerate(doc.paragraphs):
            if paragraph.text.strip() == "□" and index:
                doc.paragraphs[index - 1].paragraph_format.keep_with_next = True
                paragraph.paragraph_format.keep_together = True
            if paragraph.text == "References":
                in_references = True
                paragraph.paragraph_format.keep_with_next = True
                continue
            if in_references:
                paragraph.paragraph_format.space_after = Pt(7)
                paragraph.paragraph_format.left_indent = Inches(0.25)
                paragraph.paragraph_format.first_line_indent = Inches(-0.25)
                paragraph.paragraph_format.keep_together = True
                for run in paragraph.runs:
                    run.font.size = Pt(10)
            for run in paragraph.runs:
                if "□" in run.text:
                    run.font.name = "DejaVu Sans"
                    run.font.size = Pt(8)
        doc.save(docx_path)
        subprocess.run([args.soffice, "--headless", "-env:UserInstallation=" + (tmp / "lo-profile").as_uri(),
                        "--convert-to", "pdf", "--outdir", str(tmp), str(docx_path)], check=True)
        shutil.copyfile(tmp / "paper.pdf", root / "paper.pdf")
    print(json.dumps({"output": "paper.pdf", "references": len(items),
                      "renderer": "Pandoc native-equation DOCX and LibreOffice",
                      "source_modified": False}))


if __name__ == "__main__":
    main()
