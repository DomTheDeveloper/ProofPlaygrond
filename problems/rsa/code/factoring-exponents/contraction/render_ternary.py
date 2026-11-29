"""Render the short mathematics note with embedded fonts and vector equations."""

from functools import lru_cache
from io import BytesIO
from pathlib import Path

import fitz
from matplotlib import rcParams
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import math_to_image
from reportlab.lib import colors
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas
from reportlab.platypus import Paragraph


ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / "deliverables" / "Semiprime-contraction-modulo-three.pdf"
OUTPUT.parent.mkdir(parents=True, exist_ok=True)
base = BytesIO()
page_w, page_h = 612, 792
left, right = 54, page_w - 54
width = right - left
ink, teal, grey, rule = "#172D37", "#11655F", "#455863", "#C7D8D6"
paper = canvas.Canvas(base, pagesize=(page_w, page_h), pageCompression=1)
paper.setTitle("Semiprime contraction modulo three")
paper.setAuthor("Computational mathematics research note")
for face, name in (("Body", "DejaVuSans"), ("Strong", "DejaVuSans-Bold"), ("Title", "DejaVuSerif")):
    path = Path("/usr/share/fonts/truetype/dejavu") / (name + ".ttf")
    pdfmetrics.registerFont(TTFont(face, str(path)))
pdfmetrics.registerFontFamily("Body", normal="Body", bold="Strong")
rcParams.update({"mathtext.fontset": "stix", "pdf.fonttype": 42, "font.family": "STIXGeneral"})
formulas = []
page = 0
top = 0.0


def line(y, x1=left, x2=right, tone=rule):
    paper.setStrokeColor(colors.HexColor(tone))
    paper.setLineWidth(0.55)
    paper.line(x1, page_h-y, x2, page_h-y)


def paragraph(txt, *, size=10.5, leading=15.4, gap=9, color=ink):
    global top
    style = ParagraphStyle("note", fontName="Body", fontSize=size, leading=leading,
                           textColor=colors.HexColor(color), alignment=TA_LEFT)
    box = Paragraph(txt, style)
    _, height = box.wrap(width, 900)
    box.drawOn(paper, left, page_h - top - height)
    top += height + gap


def heading(txt):
    global top
    top += 5
    paragraph(txt, size=13.2, leading=17, gap=4, color=teal)


def page_start(title, label):
    global page, top
    page += 1
    paper.setFillColor(colors.HexColor(teal))
    paper.setFont("Strong", 8.4)
    paper.drawString(left, page_h-35, "COMPUTATIONAL NUMBER THEORY")
    paper.setFont("Body", 8.4)
    paper.drawRightString(right, page_h-35, "28 NOVEMBER 2026")
    line(46)
    paper.setFillColor(colors.HexColor(ink))
    title_size = min(23, 23 * width / pdfmetrics.stringWidth(title, "Title", 23))
    paper.setFont("Title", title_size)
    paper.drawString(left, page_h-83, title)
    top = 98
    line(751)
    paper.setFont("Body", 8.0)
    paper.setFillColor(colors.HexColor(grey))
    paper.drawString(left, page_h-766, label)
    paper.drawRightString(right, page_h-766, f"{page} / 3")


def end_page():
    if top > 748:
        raise ValueError(f"Page {page} content reaches {top}")
    paper.showPage()


@lru_cache(None)
def typeset(expr, size):
    out = BytesIO()
    math_to_image("$"+expr+"$", out, prop=FontProperties(size=size), format="pdf", color=ink)
    return out.getvalue()


def equation(expr, size=17, gap=9):
    global top
    buf = typeset(expr, size)
    with fitz.open(stream=buf, filetype="pdf") as form:
        w, h = form[0].rect.width, form[0].rect.height
    scale = min(1.0, (width-8)/w)
    w, h = scale*w, scale*h
    x = (page_w - w)/2
    formulas.append((page-1, fitz.Rect(x, top+1, x+w, top+1+h), buf))
    top += h + gap + 3


def table(rows, fracs, row_h=21):
    global top
    offsets = [left]
    for part in fracs:
        offsets.append(offsets[-1] + width * part)
    for idx, row in enumerate(rows):
        if idx == 0:
            paper.setFillColor(colors.HexColor("#EDF4F2"))
            paper.rect(left, page_h-top-row_h, width, row_h, fill=1, stroke=0)
        paper.setFillColor(colors.HexColor(teal if idx == 0 else ink))
        paper.setFont("Strong" if idx == 0 else "Body", 9.1)
        for j, value in enumerate(row):
            paper.drawString(offsets[j] + 7, page_h-top-14, value)
        top += row_h
        line(top)
    top += 9


def source(url, name):
    return f'<a href="{url}" color="{teal}"><u>{name}</u></a>'


rr = source("https://hexagonmath.org/2610.00600v1", "Rudich and Rousseau, 2026")
rm = source("https://arxiv.org/html/2610.41622v1", "Majdoddin, 2026, §2.3")
cg = source("https://github.com/google-research/google-research/tree/master/cogentic_research_papers/deterministic_factoring_l34", "Cogentic, Theorem 1.1")
repo = source("https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/c91cc3f4947caca8977e81a5d14244f73b5ae2b1", "Pinned source and definitions")

page_start("Semiprime contraction modulo three", "Semiprime counts and the crossing matrix")
paragraph("For a product of two primes, one field suffices to recover an exact count at every branch of divisor search. In this field, the matrices that connect four groups in the Rudich–Rousseau program have fewer independent rows. This gives a smaller leading width for that construction. " + rr + ".")
heading("One count per binary digit")
paragraph("Let A be the number of positive divisors of N = pq in a prefix interval. Subtract the contributions of 1 and N, which are known from their bits. What remains is the number of distinct proper divisors in that interval. Its only possible values are 0, 1 and 2, even when p = q. Its residue modulo 3 therefore recovers it exactly. At each step take the zero child if it contains a proper divisor, and the one child otherwise. The final prefix equals the smaller prime.")
heading("Which entries survive in a three-bit block?")
paragraph("Pair the row (x, y) with column (v, u). In the published block decomposition, R = 8P and C = 2I − 8P. The projector P has rank 8 in a 64-dimensional space. Over the rationals C acts by −6 on those eight directions and by 2 on the other 56. Modulo 3, the −6 vanishes. " + rm + ".")
equation(r"R=2P,\qquad C=2(I-P)\qquad\mathrm{over}\ \mathbb{F}_3")
paragraph("In t full three-bit blocks, the coefficient of degree i in the tensor product of R + zC keeps exactly those frequency words with i nonzero frequencies. Choose the i positions, one of eight XOR keys per block and one of seven nonzero frequencies per chosen position.")
equation(r"r_i=\binom{t}{i}\,8^t\,7^i,\qquad 0\leq i\leq t")
table([("Two full blocks, 4,096 rows", "Degree 0", "Degree 1", "Degree 2"),
       ("Rational ranks", "64", "960", "4,096"),
       ("Ranks modulo 3", "64", "896", "3,136")], (.47,.18,.18,.17))
paragraph("Exact finite-field elimination on all 64 XOR classes gave these three ternary ranks. A separate six-bit test recovered the smaller prime of all 22 semiprimes below 64, including squares, in 132 prefix decisions. Its multiplication table was enumerated explicitly.", size=9.5, leading=13.6)
end_page()

page_start("From rank to the sixth root", "Leading-width calculation")
paragraph("The two orientations exchange i and t − i. A rank-r factorization takes ⌈log₂ r⌉ index bits. The two ranks control the cheaper grid orientation.", size=10, leading=14, gap=5)
equation(r"r_i r_{t-i}=448^t\binom{t}{i}^2\leq 1792^t")
paragraph("Majdoddin’s rational ranks also obey the same 1792ᵗ upper bound. Rank encoding explains the leading improvement over the original implementation. Modulo three gives the smaller exact ranks on page 1 and suffices for the prefix search. In the middle layer the rational-to-ternary rank ratio tends to 7/6.")
paragraph("For λ label bits use t = ⌈λ/3⌉, with each index capped by the literal row width of 2λ bits. The grid has at most G⁴/4 rectangles. Averaging its two orientations bounds the shared width by ρG⁴λ + G³λ + O(G⁴).")
equation(r"\rho=\frac{\log_2(1792)}{12}=0.9006129101\ldots")
heading("How many rounds cross a given fraction?")
paragraph("Keep K₀ = 48, Gⱼ = 3Kⱼ⁸ and Kⱼ₊₁ = Gⱼ². The leading bound after r rounds is the product of ρ + 1/Kⱼ + 1/Gⱼ. Each entry is its first round at or below the target. The earlier column uses ρ = 11/12.", size=10, leading=14, gap=5)
table([("Target fraction", "Earlier width", "Ternary width"),
       ("1/2", "9 rounds", "7 rounds"), ("1/3", "13", "11"),
       ("1/4", "17", "14"), ("1/5", "19", "16"),
       ("1/6", "21", "18"), ("1/100", "54", "45")], (.40,.30,.30), row_h=18)
paragraph("Since the sum of all 1/Kⱼ is finite, the product is within constant factors of ρʳ. The leading width reaches 1/k in ln(k)/ln(1/ρ) + O(1) rounds. On this schedule r grows as ln ln b / ln 16 for b input bits, giving a leading fraction proportional to (ln b) raised to −0.0377552. Pricing the modified evaluator and its compiler is a separate step.")
heading("A smaller finite table and its limit")
paragraph("For any m linear combinations of the same elementary crossing terms that sum to the crossing, disjoint frequency supports and Cauchy–Schwarz give a lower bound. Grouping subsets of equal weight into batches of at most ⌈2ᵗ/m⌉ achieves the rounded bound using at most m+t pieces.", size=9.5, leading=13.6, gap=4)
equation(r"\max_\ell\, r^{\mathrm{row}}_\ell r^{\mathrm{col}}_\ell\ \geq\ 448^t\left\lceil 2^t/m\right\rceil^2\ \geq\ 1792^t/m^2",14,5)
paragraph("At t = 20 this replaces 21 pieces with 36 and cuts the largest rank product by 13.69×. The extra pieces also cost work. With subexponentially many pieces the leading exponential coefficient persists.", size=9.5, leading=13.6)
end_page()

page_start("What the zero exponent means", "Factoring time and the 2,048-bit network")
paragraph("In the public Rudich–Rousseau theorem, one deterministic machine computes the least prime factor in time bounded by every fixed positive power of N. For a semiprime one exact division returns the second factor. " + rr + ".")
heading("A closed form for every root")
paragraph("An independent November 2026 preprint gives the worst-case deterministic bound O(exp(3(ln N)³⁄⁴)). Writing the main term as a power of N supplies a direct growth law for the root denominator. " + cg + ".")
equation(r"\exp(3(\ln N)^{3/4})=N^{3/(\ln N)^{1/4}},\qquad k(N)=\frac{(\ln N)^{1/4}}{3}")
paragraph("The main term is at most the kth root once ln N ≥ (3k)⁴. Doubling k multiplies this logarithmic threshold by 16. These are inequalities for a displayed asymptotic bound. Its multiplicative constant and onset prevent a prediction in seconds at any particular input length.")
equation(r"T(N)\ \leq\ C\,\exp\!\left(\frac{2187}{256}k^3\right)N^{1/k}\qquad(k>0)",15,5)
paragraph("One C works for every k. Maximizing 3x³⁄⁴ − x/k over x ≥ 0 gives (2187/256)k³, with equality at x = (9k/4)⁴. This gives the exact dependence on k when converting the displayed envelope.", size=9.5, leading=13.6)
paragraph("For a fixed algorithm, polynomial bit time is equivalent to a uniform root bound with prefactor Bkᵈ. In one direction take k = ⌈ln N⌉, so the kth root is at most e. In the other, the maximum of xᵈ exp(−x/k) occurs at x = dk. A polynomial prefactor for classical semiprime factoring remains open.")
heading("Counting the wires for b = 2,048")
paragraph("At this length the original machine does zero recursive rounds. In its first admissible grouping, 24 groups carry actual multiplication data. Of 1,279 wires of 513 bits, 292 stay within one group and 987 connect different groups. Removing forced padding gives an outer sum over 506,331 bits.")
table([("Evaluation of the outer sum", "Width in bits"),
       ("Literal padded array", "207,804,581,115,333,120"),
       ("Independent crossing wires", "506,331"),
       ("Best largest one-vertex update", "281,637"),
       ("Best largest stored cut", "252,909")], (.59,.41))
paragraph("The last two numbers were minimized separately over all linear orders of the 24 groups by dynamic programming on 16,777,216 subsets. Internal group work and the domain restrictions inside each wire are additional considerations. These figures count indices and do not measure wall-clock time. " + repo + ".", size=9.5, leading=13.6)
end_page()

paper.save()
with fitz.open(stream=base.getvalue(), filetype="pdf") as doc:
    for number, rect, buf in formulas:
        with fitz.open(stream=buf, filetype="pdf") as form:
            doc[number].show_pdf_page(rect, form, 0)
    doc.save(OUTPUT, garbage=4, deflate=True)
