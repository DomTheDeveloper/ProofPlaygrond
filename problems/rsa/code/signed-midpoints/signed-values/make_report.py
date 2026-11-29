"""Render the illustrated note and measured central-value distributions."""
import argparse
from io import BytesIO
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
from matplotlib import font_manager, mathtext, pyplot as plt
from matplotlib.font_manager import FontProperties
import numpy as np
from reportlab.lib import colors
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.utils import ImageReader
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

DATA = Path(__file__).resolve().parent / "data"
INK = "#162B38"
BLUE = "#174765"
TEAL = "#006968"
MUTED = "#415B66"
RUST = "#AE512A"
LIGHT = "#E7F2F0"
LINE = "#CCDAD9"


def read(name):
    return json.loads((DATA / (name + ".json")).read_text())


def distribution():
    # Algebraically divided by 2^-512 before conversion to binary64 for the plot.
    public = read("holdout-products")
    pairs = read("holdout-answers")
    groups = [[], [], []]
    b = 0.6676914571896092
    for case, raw in public.items():
        p, q = map(int, pairs[case])
        assert p*q == int(raw)
        ep, eq = (1 if x % 4 == 1 else -1 for x in (p,q))
        residual = b*(ep/np.sqrt(p/(1<<1024)) + eq/np.sqrt(q/(1<<1024)))
        ix = 0 if ep == eq == -1 else 2 if ep == eq == 1 else 1
        groups[ix].append(residual)
    fig, ax = plt.subplots(figsize=(7.15, 2.28))
    fig.subplots_adjust(left=.091, right=.985, bottom=.232, top=.825)
    for data, col in zip(groups, (RUST,"#64838B",TEAL)):
        ax.hist(data, bins=np.linspace(-1.75,1.75,126), color=col, edgecolor="white", linewidth=.22)
    for x in (-1,1):
        ax.axvline(x, color=BLUE, dashes=(3,3), linewidth=.9)
    for x, s, col in [(-1.47,"Both 3 mod 4",RUST),(0,"Mixed residues",MUTED),(1.47,"Both 1 mod 4",TEAL)]:
        ax.text(x,1.04,s,ha="center",va="bottom",transform=ax.get_xaxis_transform(),fontsize=9.1,color=col,weight="semibold")
    ax.set_xlim(-1.8,1.8); ax.set_xticks([-1.5,-1,-.5,0,.5,1,1.5])
    ax.set_xlabel(r"Signed deviation $(A-L)\,2^{512}$", fontsize=9,color=INK)
    ax.set_ylabel("Product count", fontsize=9,color=INK)
    ax.tick_params(labelsize=8, colors=MUTED, length=2.8)
    ax.spines[["top","right"]].set_visible(False)
    for sp in ("bottom","left"): ax.spines[sp].set_color("#A8B9BB")
    ax.set_axisbelow(True);ax.grid(axis="y",color="#DBE4E4",linewidth=.55)
    out=BytesIO();fig.savefig(out,dpi=220,format="png",facecolor="white");plt.close(fig);out.seek(0)
    return out


class Note:
    def __init__(self, path):
        for name, family, weight in [("Body","DejaVu Sans","normal"),("Strong","DejaVu Sans","bold"),("Display","DejaVu Serif","normal")]:
            pdfmetrics.registerFont(TTFont(name,font_manager.findfont(FontProperties(family=family,weight=weight))))
        pdfmetrics.registerFontFamily("Body",normal="Body",bold="Strong",italic="Body",boldItalic="Strong")
        self.left,self.right=46,566
        self.width=self.right-self.left
        self.canvas=Canvas(str(path),pagesize=letter)
        self.canvas.setTitle("Signed L-functions and sawtooth binary search")
        self.canvas.setSubject("Numerical experiments and precision bounds for balanced semiprimes")
        self.canvas.setAuthor("Computational number theory research note")
        self.styles={
            "title":("Display",23.5,30,INK), "body":("Body",9.8,14.7,INK),
            "lead":("Body",10.8,16.0,INK), "small":("Body",8.4,12.6,MUTED),
            "sub":("Strong",12.0,16.2,TEAL), "kicker":("Strong",8.1,11,TEAL)
        }

    def para(self, s, y, role="body", x=None, width=None):
        face, size, leading, col=self.styles[role]
        x=self.left if x is None else x
        width=self.width if width is None else width
        st=ParagraphStyle(role,fontName=face,fontSize=size,leading=leading,textColor=colors.HexColor(col))
        p=Paragraph(s,st);_,h=p.wrap(width,1000);p.drawOn(self.canvas,x,y-h)
        return y-h

    def page(self, title):
        self.para("COMPUTATIONAL NUMBER THEORY   /   28 NOVEMBER 2026",752,"kicker")
        return self.para(title,733,"title")

    def end(self, n, y):
        if y<53:
            raise ValueError(f"page {n} overflows at {y:.1f}")
        c=self.canvas;c.setStrokeColor(colors.HexColor(LINE));c.line(self.left,45,self.right,45)
        c.setFont("Body",8.2);c.setFillColor(colors.HexColor(MUTED))
        c.drawString(self.left,28,"Signed L-functions and sawtooth binary search")
        c.drawRightString(self.right,28,f"{n} / 4");c.showPage()

    def equation(self, tex, y, size=15.0):
        stream=BytesIO()
        mathtext.math_to_image(tex,stream,prop=FontProperties(size=size),dpi=232,format="png",color=BLUE)
        img=ImageReader(stream);a,b=img.getSize()
        w=min(a*72/232,self.width-12);h=w*b/a
        self.canvas.drawImage(img,self.left+5,y-h,w,h,mask="auto")
        return y-h

    def table(self, rows, y, widths):
        for ix, row in enumerate(rows):
            st=ParagraphStyle("cell",fontName="Strong" if ix==0 else "Body",fontSize=8.6,leading=12.0,
                              textColor=colors.white if ix==0 else colors.HexColor(INK))
            items=[]
            for value,w in zip(row,widths):
                p=Paragraph(value,st);_,h=p.wrap(w-14,1000);items.append((p,h))
            rowh=max(h for p,h in items)+10
            c=self.canvas;c.setFillColor(colors.HexColor(TEAL if ix==0 else LIGHT if ix%2 else "#FFFFFF"))
            c.rect(self.left,y-rowh,self.width,rowh,stroke=0,fill=1)
            x=self.left
            for (p,h),w in zip(items,widths):
                p.drawOn(c,x+7,y-5-h);x+=w
            c.setStrokeColor(colors.HexColor(LINE));c.line(self.left,y-rowh,self.right,y-rowh)
            y-=rowh
        return y

    def pic(self, stream, y, height):
        img=ImageReader(stream);a,b=img.getSize();w=height*a/b
        scale=min(1,self.width/w);w*=scale;height*=scale
        self.canvas.drawImage(img,self.left+(self.width-w)/2,y-height,w,height,mask="auto")
        return y-height


def link(s,url):
    return f'<a href="{url}" color="{TEAL}"><u>{s}</u></a>'


def build(out):
    n=Note(out)
    y=n.page("A direction for the prime-product row")
    y=n.para("In a numeric search for the larger prime p of N = pq, every midpoint t above √N asks one question. Is p larger than t? A Dirichlet L-function can encode that answer exactly. We measured the cost of reading it on 31 small products and tested what the product alone reveals on 4,608 generated 2048-bit inputs.",y-9,"lead")
    y=n.para("A coefficient that points left or right",y-14,"sub")
    y=n.para("For the individual coefficient Λ₂(N) of ζ″/ζ, the exact decision and its product-only interval follow from Λ₂(N) = 2 ln(p) ln(q). Here U is the largest allowed factor, 2<super>1024</super> − 1.",y-5)
    y=n.equation(r"$p>t\quad\Longleftrightarrow\quad\Lambda_2(N)<2\ln(t)\ln(N/t).$",y-7)
    y=n.equation(r"$\frac{(\ln N)^2-\ln^2(U^2/N)}{2}\;\leq\;\Lambda_2(N)\;\leq\;\frac{(\ln N)^2}{2}.$",y-9)
    y=n.para("One full-size product reached the earlier error target of 2<super>−14</super>. Its size was 98.7456% of 2<super>2048</super>. The cutoff for the first branch fell inside its certified interval.",y-9)
    y=n.table([["Product-only estimate","Maximum error","Actual error after reveal","First-branch cutoff"],
              ["1,007,565.0797306712","0.000039835830","0.000003444967","1,007,565.0797505262"]],y-9,[151,112,116,141])
    y=n.para("The sign that separates the residue classes",y-15,"sub")
    y=n.para("At the central point s = ½, a second signal measures the two primes modulo four. The dashed lines mark deviations of one unit of 2<super>−512</super> on each side of a baseline A computed from N.",y-4)
    y=n.pic(distribution(),y-3,162)
    y=n.para("All 4,096 original products. The plotted L-values were calculated with their known factors after the public bounds were recorded. The central-value formula and universal thresholds are on page 2.",y-1,"small")
    n.end(1,y)

    y=n.page("What one more binary digit reveals")
    y=n.para("Let χ₄ be +1 at 1 modulo 4, −1 at 3 modulo 4 and zero at even integers. Define ψ<sub>N</sub>(a) = χ₄(a) for a coprime to N and zero otherwise. Its L-function omits exactly the two Euler factors at p and q from the Dirichlet beta function. Set B = β(½) and A = B(1 + χ₄(N)/√N).",y-9)
    y=n.equation(r"$A-L(\frac{1}{2},\psi_N)=B\left(\frac{\chi_4(p)}{\sqrt{p}}+\frac{\chi_4(q)}{\sqrt{q}}\right).$",y-9,16)
    y=n.para("If both primes are 1024 bits, the public baseline A always has absolute error below 2<super>−511</super>. If N = 1 modulo 4 the signs agree. The residual magnitude is then greater than 2B × 2<super>−512</super>, with 0.66769 &lt; B &lt; 0.66770. Any approximation accurate to 2<super>−512</super> determines the common sign.",y-10)
    y=n.table([["Case","What a guaranteed central reading tells us"],
             ["Both primes 1 mod 4","A − L is positive. The congruence x² = −1 mod N has a solution."],
             ["Both primes 3 mod 4","A − L is negative. The congruence x² = −1 mod N has no solution."],
             ["Opposite residues","N = 3 mod 4 identifies this class. A alone gives error below 2<super>−513</super>."]],y-10,[145,375])
    y=n.para("Knowing that bit buys six further digits of accuracy",y-15,"sub")
    y=n.para("For equal residues, write the magnitude as 2B N<super>−¼</super> cosh(ln(p/q)/4). The ratio p/q is between 1 and 2. Approximating the hyperbolic cosine by the midpoint of its possible range gives absolute error below 2<super>−518</super> for every full-width balanced input. Thus the restricted decision about −1 and an approximation at that precision determine each other.",y-5)
    y=n.para("Checks on two sets of full-size products",y-15,"sub")
    y=n.table([["Known after testing the product","Original 4,096","New 512"],
             ["Equal residues, two possible narrow intervals","2,033","247"],
             ["Opposite residues, one narrow interval","2,063","265"],
             ["Public central bounds verified after reveal","4,096","512"],
             ["Public coefficient met the 2<super>−14</super> target","1","0"]],y-7,[303,111,106])
    y=n.para("The 512 additional products came from independent generation labels. Both data sets use 1024-bit probable primes, round seeds upward to the next prime, and require a 2048-bit product. Every full-size factor candidate is distinct. The finite Euler identities use classical analytic continuation. "+link("NIST DLMF §25.15","https://dlmf.nist.gov/25.15"),y-10,"small")
    n.end(2,y)

    y=n.page("An L-function that marks one prime")
    y=n.para("Choose a negative discriminant D such that the Jacobi symbol (D/N) = −1. Then the quadratic character χ<sub>D</sub> marks one factor r with +1 and the other u with −1. Computing D used N alone for all 4,608 products. The largest |D| needed was 116. Let ψ be χ<sub>D</sub> with the primes dividing N omitted.",y-9,"lead")
    y=n.equation(r"$L(s,\psi)=L(s,\chi_D)(1-r^{-s})(1+u^{-s}).$",y-10)
    y=n.equation(r"$L'(0,\psi)=2L(0,\chi_D)\ln r.$",y-8,17)
    y=n.para("The zero at s = 0 is simple. The primitive value L(0,χ<sub>D</sub>) is a positive rational computable from D. For N = 143 and D = −4, direct numerical summation gave 2.56494935746, or ln(13). A marked factor lies between N/t and t exactly when the larger factor lies below t.",y-10)
    y=n.para("How much slope information selects the first branch?",y-13,"sub")
    y=n.para("Omitting h additional known primes with character value −1 multiplies the derivative by 2<super>h</super>. Given a slope rounded to an integer we tested whether its entire error interval selected a side. This table uses slopes synthesized from the known factors.",y-5)
    y=n.table([["Extra omitted primes h","Certified first directions / 4,096","Certified first directions / 512"],
             ["0","250","28"],["4","2,836","347"],["8","4,004","495"],["12","4,092","509"],["16","4,096","512"]],y-8,[135,200,185])
    y=n.para("Using just N, the size bounds certified the rounded original slope in 1,142 cases. Across both sets the inexpensive bounds delivered zero certain first directions. The measured derivative and the ability to choose a marking character are distinct pieces of information.",y-9)
    y=n.para("Where the recent proof enters",y-13,"sub")
    y=n.para("Sutherland’s verification records a zero-location theorem for every Dirichlet character. Using it in the least-prime bound of Lamzouri, Li and Soundararajan limits the required witness search to primes through (ln N)² for these balanced inputs. The identity for the slope follows directly from the displayed Euler factors. "+link("MIT verification","https://math.mit.edu/~drew/grh/")+" · "+link("Least-witness theorem 1.1(2)","https://www.math.ksu.edu/about/personal/xiannan/papers/QuaResL1ver2Sound.pdf"),y-5)
    n.end(3,y)

    y=n.page("Ten squarings and the cost of a reading")
    y=n.para("At s = 1/1024, let F = L(s,ψ<sub>N</sub>)/β(s), η = χ₄(N), z = N<super>s</super>(1 − F) + η and w = ηN<super>s</super>. The quantities z and w are the sum and product of two signed 1024th roots. Squaring each root ten times recovers the sum p + q.",y-7)
    y=n.equation(r"$(z,w)\longmapsto(z^2-2w,w^2),\qquad z_{10}=p+q.$",y-7)
    y=n.para("One sufficiently accurate L-value fixes the entire row. A public multiplier made from 1,054 additional known primes sufficed for nearest-integer calibration on every full-size case, increasing the character level to at most 15,216 bits. Computing this rounded observable from an arbitrary 2048-bit product is the unresolved step.",y-8)
    y=n.para("A full direct calculation on an 88-bit product",y-12,"sub")
    y=n.para("<b>226921472614710861155239381 = 16674300771781 × 13609054779601</b>",y-4)
    y=n.para("The computation measured L(½) ≈ 0.6676911126837349 and L(1/1024) ≈ 0.00042656591193655 from the product. Each gave the same sum, 30,283,355,551,382. Its first four row comparisons were right, left, right, left. The first midpoint was 16,328,049,484,753.",y-5)
    y=n.table([["Product bits","Full interval search","Full-grid L evaluation","Windowed L evaluation"],
             ["52","0.031 s","0.185 s","0.232 s"],["72","3.61 s","7.01 s","1.39 s"],["88","—","—","66.76 s"]],y-8,[85,144,140,151])
    y=n.para("Single runs on the same inputs. Dashes mark methods without a completed timing at that size. At 88 bits, 66.73 seconds went into identifying noncoprime positions using interval products. Only 0.04 seconds remained for the weighted sums and decoding. All 31 fresh products through 88 bits passed the exact multiplication check.",y-7,"small")
    y=n.para("Literature closest to the missing comparison",y-12,"sub")
    y=n.para("Shunia’s November 2 preprint tests whether a prescribed binary prefix contains any divisor, then recovers a factor bit by bit. It claims deterministic time 2<super>O(n/√log n)</super> for n input bits. This is a direct analogue of asking which part of the row contains the answer. "+link("Preprint and provenance","https://hexagonmath.org/2610.00711v1"),y-4)
    y=n.para("Johansson’s high-precision bound fixes the character. Our imprimitive level grows with N. The November 26 multilevel-descent preprint uses varying number fields and claims an expected subexponential factoring bound. Neither supplies a cheap evaluation of this derivative or real value. "+link("Johansson","https://arxiv.org/abs/2110.10583")+" · "+link("Multilevel descent","https://crypto.sjtu.edu.cn/factoring.pdf"),y-6)
    y=n.para("The accompanying archive includes the products, per-case results, factor-based calibration data, source, and full derivations. "+link("A339116","https://oeis.org/A339116")+" · "+link("Theta methods","https://arxiv.org/abs/math/0207280")+" · "+link("Interval products","https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf"),y-8,"small")
    n.end(4,y)
    n.canvas.save()


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("output",type=Path)
    build(p.parse_args().output)
