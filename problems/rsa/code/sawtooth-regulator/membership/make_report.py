"""Lay out the short research report. The full proof and replay steps are in README.md."""
from pathlib import Path
import json
from xml.sax.saxutils import escape
from reportlab.lib import colors
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas
from reportlab.platypus import Paragraph

ROOT=Path(__file__).resolve().parent
OUT=ROOT/"results"
FONTS=Path("/usr/share/fonts/truetype/dejavu")
for name,file in (("Body","DejaVuSans.ttf"),("Heavy","DejaVuSans-Bold.ttf"),("Display","DejaVuSerif.ttf")):
    pdfmetrics.registerFont(TTFont(name,str(FONTS/file)))
navy="#173342";teal="#11685B";muted="#52646B";line="#CBDBD7";pale="#E4F0EB"
ink=colors.HexColor
pdf=canvas.Canvas(str(ROOT/"sawtooth_membership.pdf"),pagesize=letter)
pdf.setTitle("Certifying a sawtooth branch")
pdf.setAuthor("Computational number theory study")
M=48;W=516;H=792


def txt(value,x,y,font="Body",size=9.7,color=navy):
    pdf.setFillColor(ink(color));pdf.setFont(font,size);pdf.drawString(x,y,value)


def para(value,y,size=10.3,color=navy,width=W,x=M,font="Body",leading=None):
    style=ParagraphStyle("text",fontName=font,fontSize=size,leading=leading or size*1.48,textColor=ink(color),alignment=TA_LEFT)
    el=Paragraph(value,style)
    _,hh=el.wrap(width,700);el.drawOn(pdf,x,y-hh)
    return y-hh-10


def title(heading,sub):
    txt("Computational number theory",M,752,"Heavy",9,teal)
    txt(heading,M,703,"Display",27,navy)
    return para(sub,680,size=10.5,color=muted)


def head(value,y):
    txt(value,M,y-8,"Heavy",13,teal)
    return y-24


def table(rows,widths,y,small=9.1):
    xstarts=[M]
    for w in widths[:-1]:xstarts.append(xstarts[-1]+w)
    for idx,row in enumerate(rows):
        style=ParagraphStyle("cell",fontName="Heavy" if idx==0 else "Body",fontSize=small,
                             leading=small*1.33,textColor=ink(teal if idx==0 else navy))
        cells=[Paragraph(escape(str(v)),style) for v in row]
        heights=[c.wrap(w-14,200)[1] for c,w in zip(cells,widths)]
        height=max(heights)+11
        pdf.setFillColor(ink(pale if idx==0 else "#F6F8F7" if idx%2==0 else "#FFFFFF"))
        pdf.rect(M,y-height,sum(widths),height,fill=1,stroke=0)
        for x,c,hh in zip(xstarts,cells,heights):c.drawOn(pdf,x+7,y-6-hh)
        pdf.setStrokeColor(ink(line));pdf.setLineWidth(.5);pdf.line(M,y-height,M+sum(widths),y-height)
        y-=height
    return y-15


def footer(page):
    pdf.setStrokeColor(ink(line));pdf.line(M,42,M+W,42)
    txt("Sawtooth membership",M,27,size=8,color=muted)
    pdf.setFont("Body",8);pdf.drawRightString(M+W,27,str(page));pdf.showPage()


def link(label,url,y):
    txt(label,M,y,"Body",8.1,teal);width=pdfmetrics.stringWidth(label,"Body",8.1)
    pdf.linkURL(url,(M,y-2,M+width,y+9),relative=0,thickness=0)
    return y-13


y=title("Certifying a sawtooth branch","A regulator multiple can certify the direction of a prime-row search. Its continued-fraction midpoint can reveal a factor, or give a modular witness that eliminates candidate rows.")
y=head("A first turn determined from a scalar",y-7)
y=para("Take N = 249,919 with the promise that both factors have nine bits. The possible larger prime lies between 500 and 511. The first cut is 505. With multiplier 37, the analytic evaluator enclosed the class number times the regulator for the radicand 37N. A jump to its midpoint produced the following certificate.",y)
pdf.setFillColor(ink(pale));pdf.roundRect(M,y-49,W,49,6,fill=1,stroke=0)
txt("176,683² ≡ 37  (mod 249,919)",M+15,y-31,"Display",19,teal);y-=63
y=para("For every prime divisor r of N, 37 is a square modulo r. Quadratic reciprocity then makes r a square modulo 37. Each odd candidate in the left child violates that condition.",y)
y=table([["Left-child candidate","Residue mod 37","Quadratic character"],
         ["501","20","−1"],["503","22","−1"],["505","24","−1"]],[172,155,189],y)
y=para("The search goes right. Prime 503 is excluded by the certificate. The larger factor is 509, verified afterward by 491 × 509 = 249,919. The certificate can be checked by modular multiplication without either factor.",y)
y=head("When the multiplier supplies this information",y-5)
y=para("For N ≡ 3 (mod 4), take a prime t ≡ 5 (mod 8) with (N/t) = +1, coprime to N and smaller than N/4. A nontrivial central norm either shares a proper divisor with N or yields a square root of t modulo N. In the second case both hidden primes must be quadratic residues modulo t. Many broad intervals still contain allowed residues on both sides.",y)
assert y>50,y
footer(1)

y=title("When a split is forced","Write N = Pq. A public list of positive multipliers m gives real quadratic radicands d = mN. The table gives sufficient conditions for at least one midpoint on that list to split N.")
y=head("The central denominator",y-4)
y=para("Choose squarefree d ≡ 3 (mod 4). Its even continued-fraction period has a midpoint denominator Q greater than one. It divides 2d, and a convergent solves x² − dy² = ±Q. If all possible nontrivial absolute norms dividing 2m are locally impossible, Q must share exactly one of the two hidden primes. An elementary complementary norm handles the case where Q is divisible by N. [1]",y,size=9.6)
y=table([["P, q mod 8","Auxiliaries mod 8","Symbols at P, q"],
         ["1, 1","3 and 5","(+, −) and (−, +)"],["1, 3 or 1, 7","5","(−, +)"],
         ["1, 5","3","(−, +)"],["3, 3","7","(+, −)"],["3, 5 or 5, 7","1","(+, −)"],
         ["3, 7","3","(+, +)"],["5, 5 or 7, 7","3","(+, −)"]],[156,160,200],y,8.8)
y=para("The names P and q in each row follow the displayed residue order. The symbols are for each auxiliary at those primes. Each template was checked symbolically and with independent, finite square-residue tables. The solver enumerates multipliers using N. The unknown sign pattern is used to prove that the list contains a productive one.",y,size=9.6)
y=head("A conditional reduction",y-2)
y=para("If T = hR is known to absolute interval width one, one of T/2, T/4, … is an odd multiple of R/2. Classical ideal arithmetic navigates to its neighborhood in polynomial time. Any verified positive integer multiple of R also works. [2]",y,size=9.6)
y=para("Under the extended Riemann hypothesis, the required auxiliary primes can each be bounded by O((log N)²). This uses a degree-16 abelian field with log discriminant O(log N) and the Bach–Sorenson bound. An efficient width-one hR evaluator on those radicands would consequently give a polynomial-time factoring algorithm for odd squarefree semiprimes. The cost of that evaluator remains open. [3]",y,size=9.6)
assert y>50,y
footer(2)

y=title("What the computations establish","Public-input decisions, tests with supplied scalar intervals, and checks using known labels have different evidentiary weight.")
y=table([["Test","Observed result"],["128 small inputs across all ten mod-8 cases","128 splits from N alone in 208 analytic evaluations."],
         ["Previously unproductive untwisted centers","3/3 80-bit products split from fresh regulator multiples. The respective multipliers were 13, 5 and 29."],
         ["Fresh 80- and 96-bit products","First budget split 11/12 and 2/4. Larger budgets on the three unresolved products brought the totals to 12/12 and 4/4."],
         ["Original 48-bit calculation","An hR interval of width about 0.5 gave 13,156,357 in about 0.017 s of navigation after the analytic evaluation."],
         ["8,192 full-width products, labels used","For every product, a multiplier at most 671 was proved sufficient using its known factors. The first pass through 199 covered 8,173."],
         ["16 full-width products, only N supplied","Two multipliers per input and 3,200,000 norm candidates in total. No unit relation or certified direction was obtained."]],[218,298],y-1,9.05)
y=head("The Pascal residue also contains the bit",y-2)
y=para("For q &lt; P &lt; 2q and 0 ≤ k &lt; 2q, the least nonnegative residue of (−1)ᵏ binom(N−1,k) mod N takes three values. They are 1 below q, N + 1 − P from q up to P, and N + 1 − P − q from P onward. Its parity is exactly the branch bit k &lt; P. This identity passed 136,494 coefficient checks. A cheap four-way fold of the coefficients predicted 4,006 of 8,192 full-width turns.",y,size=9.6)
y=para("For the first independent 2,048-bit product, the analytic evaluator planned roughly 4.74 × 10³⁰⁹ terms even without a twist. The bottleneck is obtaining the scalar interval or a unit multiple at that scale. The full proofs, receipts, budgets, code and additional runs are included in the companion archive.",y,size=9.6)
y=head("Sources",y-2)
y=link("[1] Mollin, Diophantine Equations and Congruences, equations (2.2) to (2.4)", "https://www.m-hikari.com/ija/ija-password-2007/ija-password5-8-2007/mollinIJA5-8-2007.pdf",y-2)
y=link("[2] Hallgren, section 2, classical reduced-ideal navigation", "https://public.csusm.edu/ssharif/crypto/Hallgren-Pell.pdf",y)
y=link("[3] Bach and Sorenson, Explicit bounds for primes in residue classes", "https://www.ams.org/mcom/1996-65-216/S0025-5718-96-00763-6/S0025-5718-96-00763-6.pdf",y)
assert y>48,y
footer(3)
pdf.save()
