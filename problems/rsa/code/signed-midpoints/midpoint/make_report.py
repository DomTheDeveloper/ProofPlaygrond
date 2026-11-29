"""Render the midpoint tests and the measured full-size experiments."""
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

RESULTS = Path(__file__).resolve().parent / "results"
INK = "#162B38"
BLUE = "#174765"
TEAL = "#006968"
MUTED = "#415B66"
RUST = "#AE512A"
LIGHT = "#E7F2F0"
LINE = "#CCDAD9"


class Note:
    def __init__(self, path):
        for name, family, weight in [("Body","DejaVu Sans","normal"),("Strong","DejaVu Sans","bold"),("Display","DejaVu Serif","normal")]:
            pdfmetrics.registerFont(TTFont(name,font_manager.findfont(FontProperties(family=family,weight=weight))))
        pdfmetrics.registerFontFamily("Body",normal="Body",bold="Strong",italic="Body",boldItalic="Strong")
        self.left,self.right=46,566
        self.width=self.right-self.left
        self.canvas=Canvas(str(path),pagesize=letter)
        self.canvas.setTitle("The RSA-2048 midpoint experiment")
        self.canvas.setSubject("Certified arithmetic exclusions, full-size examples and Dirichlet character measurements")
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
        c.drawString(self.left,28,"The RSA-2048 midpoint experiment")
        c.drawRightString(self.right,28,f"{n} / 5");c.showPage()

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


def sieve_chart():
    data = json.loads((RESULTS / "midpoint-margin.json").read_text())
    stages = ["All", "64 & 27", "11", "23", "47", "71", "113"]
    counts = [data["total_half_sums_checked"]]
    counts.extend(data["stage_counts"][key] for key in ("64_and_27","11","23","47","71","113"))
    heights = np.log10(np.array(counts, dtype=float)+1)
    fig, ax = plt.subplots(figsize=(7.2, 2.05))
    fig.subplots_adjust(left=.085, right=.977, bottom=.245, top=.88)
    ax.bar(range(len(stages)), heights, color=[BLUE]+[TEAL]*5+[RUST], width=.50)
    for i,(count,height) in enumerate(zip(counts,heights)):
        label = (f"{count/1e9:.2f}B" if count>=1e9 else f"{count/1e6:.2f}M"
                 if count>=1e6 else f"{count:,}")
        ax.text(i,height+.20,label,ha="center",va="bottom",fontsize=8.5,
                color=RUST if not count else INK, weight="semibold")
    ax.set_xticks(range(len(stages)), stages)
    ax.set_yticks([0,3,6,9], ["0","3","6","9"])
    ax.set_ylim(0,10.9)
    ax.set_ylabel("log₁₀(count + 1)", fontsize=8.6,color=INK)
    ax.set_xlabel("Cumulative modular tests, ending at the indicated prime",fontsize=9,color=INK)
    ax.tick_params(colors=MUTED,length=0,labelsize=8.5)
    ax.spines[["top","right","left"]].set_visible(False)
    ax.spines["bottom"].set_color("#A8B9BB")
    ax.set_axisbelow(True)
    ax.grid(axis="y",color="#DCE7E5",linewidth=.6)
    out=BytesIO()
    fig.savefig(out,dpi=230,format="png",facecolor="white")
    plt.close(fig)
    out.seek(0)
    return out


def build(out):
    n=Note(out)
    y=n.page("A midpoint test on RSA-2048")
    y=n.para("The larger prime of the published RSA-2048 number lies at least 142,650,556,465 integer positions from the first arithmetic midpoint of the balanced-factor search. Two independent computations establish this exclusion from the public number. Both sides of the midpoint remain possible.",y-10,"lead")
    y=n.para("The comparison being tested",y-16,"sub")
    y=n.para("Write N = pq with p &gt; q, R = ⌊√N⌋ and U = 2<super>1024</super> − 1. For two 1024-bit factors the larger prime lies in [R + 1, U]. The sawtooth row increases with p, so a comparison on this numeric prime axis is also a comparison of rows. Distances below count integer positions.",y-5)
    y=n.equation(r"$t=\left\lfloor\frac{R+1+U}{2}\right\rfloor,\qquad |p-t|\ \geq\ 142{,}650{,}556{,}465.$",y-13,16)
    y=n.para("What the same two windows recovered",y-18,"sub")
    y=n.table([["Inputs","Window per location","Verified factor pairs"],
               ["Published RSA-2048","2<super>34</super> half-sums","0 of 1"],
               ["Generated comparison products","2<super>20</super> half-sums","0 of 4,608"],
               ["Designed 2048-bit controls","2<super>20</super> half-sums","8 of 8"]],y-7,[216,153,151])
    y=n.para("One window was centered on the arithmetic cut in half-sum coordinates. The other started at the first integer above √N. The eight controls were deliberately placed near one of these locations. Their solver received only the products. All 16 recovered factors passed a primality-proving test and multiplied back to their inputs.",y-12)
    y=n.para("On the public challenge, 285,301,112,939 consecutive positions for p were eliminated around t. This is about 2<super>−982.85</super> of the balanced search interval. The finite exclusion itself holds for this choice of t regardless of the factor-width assumption.",y-10)
    y=n.para("The comparison set reused 4,096 previous products and 512 separately generated products. Each used distinct 1024-bit probable primes obtained by rounding pseudorandom seeds upward. The data support a measured result on this specific sample.",y-13,"small")
    y=n.para("The challenge integer and the ordering of the prime products are recorded here. "+link("RSA-2048 challenge number","https://en.wikipedia.org/wiki/RSA_numbers#RSA-2048")+" · "+link("OEIS A339116","https://oeis.org/A339116"),y-9,"small")
    n.end(1,y)

    y=n.page("Which midpoint gives a direction?")
    y=n.para("The integer half-sum H = (p + q)/2 links the sawtooth row to Fermat’s difference of squares. For x above √N, h(x) increases. The direction of p − t is therefore exactly the direction of H − h(t).",y-10,"lead")
    y=n.equation(r"$h(x)=\frac{x+N/x}{2},\quad H^2-N=\left(\frac{p-q}{2}\right)^2,\quad p=H+\sqrt{H^2-N}.$",y-10,15)
    y=n.para("Arithmetic midpoint",y-17,"sub")
    y=n.para("An integer H fails if H² − N is a nonsquare modulo any tested modulus. Across the 4,608 ordinary midpoint windows, the initial 4,831,838,208 candidates all failed. The minimum certified distance on any input was 3,343,370 integer positions. The median of the distance bounds was 4,883,111.5.",y-5)
    y=n.pic(sieve_chart(),y-6,145)
    y=n.para("On the published challenge the arithmetic window was 16,384 times wider than on each ordinary input. Modulo 64, 27 and the odd primes through 127 sufficed. A second implementation combined residue classes with the Chinese remainder theorem and applied Euler’s criterion. Both implementations found the windows empty.",y-8)
    y=n.para("Logarithmic midpoint",y-14,"sub")
    y=n.para("Bisect the logarithm of d = p − R on 1 ≤ d ≤ D = U − R. The first cutoff is g = R + ⌊√D⌋. It allows at most one integer H below h(g), because h(g) − √N = (g − √N)²/(2g) &lt; 1 throughout this domain.",y-5)
    y=n.para("RSA-2048 gives p &gt; g with an empty integer interval. All 4,608 ordinary products also went right. At the next logarithmic cut on RSA-2048, the newly covered interval contains about 2<super>506.54</super> raw half-sums. The first decision cuts the logarithmic distance range in half while eliminating a small fraction of integer positions.",y-8)
    y=n.para(link("Erra and Grenier on the Fermat geometry","https://eprint.iacr.org/2009/318")+" · "+link("Bower, Evans, Luo and Miller on modular coordinate sums","https://arxiv.org/abs/1212.2930"),y-10,"small")
    n.end(2,y)

    y=n.page("Four signs can decide a branch")
    y=n.para("For a negative fundamental discriminant D with χ<sub>D</sub>(N) = −1, exactly one of p and q has character +1. Call that factor r. Remove the Euler factors at p and q from the primitive L-function to give the imprimitive character ψ<sub>D</sub>. Its slope at zero encodes the size of r.",y-9,"lead")
    y=n.equation(r"$L'(0,\psi_D)=2L(0,\chi_D)\,\ln r.$",y-12,17)
    y=n.para("For N = 2,279 and t = 55, the four integer readings below were calculated from the product by interval arithmetic. Each one alone permits the cutoff. If p were at least 55, the rounded readings would force these signs at p.",y-12)
    y=n.table([["Discriminant D","Nearest integer to the slope","Sign required if p ≥ 55"],
               ["−8","8","+1"],["−15","16","+1"],["−20","15","−1"],["−24","16","+1"]],y-9,[122,205,193])
    y=n.para("The discriminants multiply to 240². Multiplicativity of the quadratic character forces the product of their signs at p to be +1. The table would give −1. Hence <b>p &lt; 55</b>, as verified by 2,279 = 53 × 43. Evaluating the toy example explicitly enumerated gcds, which already expose the small factors.",y-12)
    y=n.para("What was available at 2048 bits",y-15,"sub")
    y=n.table([["Information given to the comparison","Arithmetic directions certified"],
               ["Product and factor-size bounds, |D| ≤ 2,048","0 of 4,608, from 11,890 rounded values"],
               ["Factor-derived readings, |D| ≤ 64, taken separately","2,916 of 4,608"],
               ["Same readings, combined by character multiplication","2,978 of 4,608"],
               ["Factor-derived readings, adding characters until decided","4,608 of 4,608, median 7 readings"]],y-8,[282,238])
    y=n.para("Under the balanced-size assumption, the public RSA-2048 value at D = −3 lies between 473.02253 and 473.18848. It rounds to 473 and permits both arithmetic directions. Johansson’s precision theorem assumes a fixed character. Here the imprimitive character changes with the input integer. "+link("Johansson, Theorem 1","https://arxiv.org/abs/2110.10583")+" · "+link("NIST DLMF","https://dlmf.nist.gov/25.15"),y-11,"small")
    n.end(3,y)

    y=n.page("How much precision recovers a row?")
    y=n.para("For distinct primes the coefficient Λ₂(N) of ζ″/ζ equals 2 ln(p) ln(q). Define Λ(x) = 2 ln(x) ln(N/x) and regard the larger root x as a continuous function of the half-sum H. Then Λ decreases as x increases. A reading below Λ(t) places p to the right of t.",y-8,"lead")
    y=n.equation(r"$-\frac{d\Lambda}{dH}=\frac{4\ln(p/q)}{p-q}\ >\ \frac{4}{2^k}\qquad (p,q<2^k).$",y-12,16)
    y=n.para("The middle expression is four divided by the logarithmic mean of p and q. By the mean value theorem that mean lies between the two primes. A coefficient interval of width W therefore gives a half-sum interval of width less than W × 2<super>k−2</super>.",y-13)
    y=n.para("With k = 1,024 the integer constraint gives a precision tradeoff",y-17,"sub")
    y=n.table([["Coefficient supplied to nearest","Maximum possible integer half-sums","Measured on 4,608 inputs"],
               ["1,022 binary fractional places","1","4,608 unique sums"],
               ["1,002 binary fractional places","1,048,576","741,738 to 1,041,983 sums before the sieve"]],y-7,[158,173,189])
    y=n.para("All 4,608 coefficients in this table were generated using the known factors. For the public challenge the exclusion on page 1 gives a sufficient error bound of 2<super>−989</super> to decide this particular midpoint. Obtaining a coefficient with that guaranteed accuracy from the product is the open computational step.",y-13)
    y=n.para("Two controls at the same cutoff",y-16,"sub")
    y=n.para("Two designed products share 1,022 leading binary digits and have the same arithmetic cutoff t = 15 × 2<super>1020</super>. Their larger primes lie at t − 1,042,411 and t + 556,633. Both tagged derivatives equal the logarithm of their respective larger prime.",y-6)
    y=n.table([["Comparison across this pair","Identical rounded values at every precision"],
               ["Tagged derivative","0 through 998 binary fractional places"],
               ["Coefficient Λ₂","0 through 1,003 binary fractional places"]],y-8,[211,309])
    y=n.para("These coincidences were independently checked with 4,096-bit enclosing intervals. The matched inputs document the behavior of the stated observables near a cutoff. Both products were recovered by the arithmetic window on page 1.",y-12,"small")
    n.end(4,y)

    y=n.page("What survives the tests")
    y=n.para("Constructed full-width examples show how sensitive the original arithmetic direction can be. In five pairs of 2048-bit products, flipping exactly one bit reversed the correct direction. For changes at bit 1, 511 or 1024, the integer midpoint itself stayed identical. The other examples flip bit 1536 or 2000. Bit indices start at zero.",y-8,"lead")
    y=n.para("Thus for each of the first three bits tested there are two inputs that agree at all other 2,047 bits and at t, yet require opposite answers. In the bit-1 example the two products differ by just two. All 36 distinct factors across the constructed controls and bit-flip pairs passed a primality-proving test.",y-9)
    y=n.para("Why more small-prime tests still leave both branches",y-15,"sub")
    y=n.para("Consider the sum S = p + q. For any odd prime ℓ ≥ 5 coprime to N, pairing a with N/a leaves (ℓ − 2 − (N/ℓ))/2 distinct residues of S with two simple roots modulo ℓ. Here (N/ℓ) is the Legendre symbol. Each simple root lifts to all powers. Special lifting classes modulo 128 and 27 handle 2 and 3. The Chinese remainder theorem then gives a lower bound on the number of admissible sums in each real interval.",y-5)
    y=n.table([["Primes tested to all powers","Lower bound on surviving integer sums"],
               ["Through 719, public RSA-2048","More than 2<super>881</super> on each side of t"],
               ["Through 719, all 4,608 comparisons","More than 2<super>869</super> on each side of every t"]],y-9,[225,295])
    y=n.para("These sums admit solutions to the quadratic equation locally at every tested prime power. Integer factors additionally require a single exact square over the integers. "+link("Bower et al.","https://arxiv.org/abs/1212.2930")+" · "+link("Hensel lifting","https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf"),y-8,"small")
    y=n.para("Papers closest to the missing left/right test",y-14,"sub")
    y=n.para("<b>Sam Blake.</b> Converts a Fermat factor-ratio search into a binary classification problem and reports what its experiments achieved. "+link("2023 preprint","https://arxiv.org/abs/2308.12290"),y-5)
    y=n.para("<b>Joseph Shunia.</b> Counts divisors with prescribed prefixes. The 2026 preprint gives a successive-bit procedure and claims deterministic time 2<super>O(n/√log n)</super> in the bit length n. This is the closest exact direction query found. "+link("Preprint","https://hexagonmath.org/2610.00711v1"),y-7)
    y=n.para("<b>Multilevel descent and the RH verification.</b> The November 26 preprint claims an expected L<sub>N</sub>[1/3, 2.97] bound under Dirichlet GRH for its number-field method. The separately verified zero-location theorem concerns Dirichlet L-functions. Computing the marked derivative for this midpoint still requires a numerical evaluation. "+link("Multilevel descent","https://crypto.sjtu.edu.cn/factoring.pdf")+" · "+link("MIT verification record","https://math.mit.edu/~drew/grh/"),y-7)
    n.end(5,y)
    n.canvas.save()


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    build(parser.parse_args().output)
