"""Render the results, the factor-row geometry and the analytic coefficient test."""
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

ROOT=Path(__file__).resolve().parent
DATA=ROOT/"data"
TEAL="#006b69"; BLUE="#12323b"; TEXT="#192d35"; MUTED="#48616c"; LINE="#c4d5d6"
GOLD="#a44b14"; PALE="#e9f4f2"


def chart():
    numbers=json.loads((DATA/"holdout-products.json").read_text())
    answers=json.loads((DATA/"holdout-answers.json").read_text())
    x=[]; targets=[]
    for name, string in numbers.items():
        n=int(string);p,q=map(int,answers[name])
        y=n/(1<<2048)
        x.append(y)
        targets.append(4*np.sin(np.pi*1023*np.log(p/q)/(2048*np.log(2)+np.log(y)))**2)
    x=np.array(x); targets=np.array(targets)
    keys=list(numbers)
    chosen=np.array([keys.index(c) for c in ["holdout-00146","holdout-01913"]])
    Figure, axes=plt.subplots(1,2,figsize=(8.4,2.95),gridspec_kw={"width_ratios":[1.35,1.]},layout="constrained")
    for ax,domain,lim in zip(axes,[(.5,1),(.94,1)],[(0,4.15),(0,.09)]):
        ax.set_xlim(*domain);ax.set_ylim(*lim)
        xx=np.linspace(*domain,410)
        upper=2-2*np.cos(2*np.pi*1023*(-np.log(xx))/(2048*np.log(2)+np.log(xx)))
        ax.fill_between(xx,0,upper,color="#e7f3f1")
        ax.scatter(x,targets,s=4.3,alpha=.33,color="#327684",edgecolors="none",rasterized=True,zorder=2)
        ax.plot(xx,upper,color=TEAL,lw=1.65,zorder=3)
        ax.scatter(x[chosen],targets[chosen],color=GOLD,edgecolor="white",linewidth=.45,s=33,zorder=5)
        ax.spines[["top","right"]].set_visible(False)
        for side in ["left","bottom"]:ax.spines[side].set_color("#a2b7b9")
        ax.grid(axis="y",color="#d9e3e4",lw=.5)
        ax.tick_params(axis="both",labelsize=8,length=3,colors=MUTED)
        ax.set_xlabel(r"Product size  $N/2^{2048}$",color=TEXT,fontsize=9)
    axes[0].set_ylabel(r"First reading  $D_{1023}$",fontsize=9,color=TEXT)
    axes[0].set_title("All 4,096 generated products",loc="left",fontsize=10.6,color=BLUE,fontweight="bold")
    axes[1].set_title("Upper end of the size range",loc="left",fontsize=10.6,color=BLUE,fontweight="bold")
    axes[1].axhline(1/128,lw=1,dashes=(3,2),color=GOLD)
    axes[1].text(.941,1/128+.0016,"maximum certified width",fontsize=7.5,color=GOLD)
    axes[1].set_yticks([0,.02,.04,.06,.08])
    out=BytesIO();Figure.savefig(out,format="png",dpi=245,bbox_inches="tight",pad_inches=.04)
    plt.close(Figure);out.seek(0)
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path);args=parser.parse_args()
    for tag,family,weight in [("Body","DejaVu Sans","normal"),("Strong","DejaVu Sans","bold"),("Headline","DejaVu Serif","normal")]:
        pdfmetrics.registerFont(TTFont(tag,font_manager.findfont(FontProperties(family=family,weight=weight))))
    pdfmetrics.registerFontFamily("Body",normal="Body",bold="Strong",italic="Body",boldItalic="Strong")
    c=Canvas(str(args.output),pagesize=letter);c.setTitle("Sawtooth binary search from the product alone")
    c.setAuthor("Computational number theory research note")
    left=47;right=565;width=right-left
    styles={"body":("Body",10.3,15.25,TEXT),"small":("Body",8.8,12.5,MUTED),
            "title":("Headline",25.4,32,BLUE),"sub":("Strong",13.3,17.8,TEAL),
            "kicker":("Strong",8.7,12,TEAL),"large":("Body",11.1,16.4,TEXT)}

    def txt(s,y,typ="body",x=left,w=width):
        fn,fs,lead,col=styles[typ]
        st=ParagraphStyle(typ,fontName=fn,fontSize=fs,leading=lead,textColor=colors.HexColor(col))
        obj=Paragraph(s,st);_,h=obj.wrap(w,1500);obj.drawOn(c,x,y-h)
        return y-h

    def heading(title):
        txt("COMPUTATIONAL NUMBER THEORY   /   28 NOVEMBER 2026",752,"kicker")
        return txt(title,730,"title")

    def eq(s,y):
        stream=BytesIO();mathtext.math_to_image(s,stream,prop=FontProperties(size=16),dpi=230,format="png",color=BLUE)
        image=ImageReader(stream);a,b=image.getSize();w=min(a*72/230,width-18);h=w*b/a
        c.drawImage(image,left+6,y-h,width=w,height=h,mask="auto");return y-h

    def table(rows,y,widths):
        for ix,row in enumerate(rows):
            head=ix==0
            st=ParagraphStyle("cell",fontName="Strong" if head else "Body",fontSize=8.9,leading=12.2,
                              textColor=colors.white if head else colors.HexColor(TEXT))
            things=[]
            for v,wide in zip(row,widths):
                a=Paragraph(v,st);_,h=a.wrap(wide-13,1000);things.append((a,h))
            h=max(h for a,h in things)+10.5
            c.setFillColor(colors.HexColor(TEAL if head else (PALE if ix%2 else "#ffffff")))
            c.rect(left,y-h,sum(widths),h,fill=1,stroke=0)
            xx=left
            for (a,hh),wide in zip(things,widths):
                a.drawOn(c,xx+6.5,y-5.2-hh);xx+=wide
            c.setStrokeColor(colors.HexColor(LINE));c.line(left,y-h,right,y-h);y-=h
        return y

    def foot(page,last):
        if last<50:raise RuntimeError(f"page {page} exceeded the text area: {last}")
        c.setStrokeColor(colors.HexColor(LINE));c.line(left,44,right,44)
        c.setFont("Body",8.4);c.setFillColor(colors.HexColor(MUTED))
        c.drawString(left,28,"Sawtooth binary search from the product alone");c.drawRightString(right,28,f"{page} / 3");c.showPage()
    def link(label,url):
        return f'<link href="{url}" color="{TEAL}"><u>{label}</u></link>'

    y=heading("Sawtooth binary search from the product alone")
    y=txt("A factor-row search recovered all 48 generated semiprimes from 24 through 96 bits. On 4,096 fresh 2048-bit products, a size bound certified two first harmonic readings to absolute error 1/256. The first arithmetic midpoint remained undecided in both cases.",y-12,"large")
    y=txt("What the two full-size readings tell us",y-19,"sub")
    y=txt("Write N = pq, with distinct 1024-bit primes p &gt; q and a 2048-bit product. Near the top of the product-size range, both primes must be near the top of theirs. That fact bounds the first harmonic before either prime is known.",y-5)
    y=eq(r'$D_m=2-2\cos\!\left(2\pi m\,\frac{\ln(p/q)}{\ln N}\right),\qquad m=1023.$',y-8)
    y=table([["Case","Estimate from N","Value after reveal","First cutoff*","Revealed side"],
             ["00146","0.00281394","0.00018571","0.00141330","Left"],
             ["01913","0.00163303","0.00177447","0.00081926","Right"]],y-10,[55,125,125,111,102])
    y=txt("* The cutoff is the value of the first harmonic at the midpoint of the feasible row interval. Each certified reading interval included its cutoff.",y-6,"small")
    img=ImageReader(chart());a,b=img.getSize();h=width*b/a
    c.drawImage(img,left,y-15-h,width=width,height=h,mask="auto");y-=h+15
    y=txt("Each dot is the true reading calculated from the withheld factors after the run. The teal curve is the upper bound computed from N alone. Orange points mark the two certificates. The expanded panel uses its own vertical scale.",y-7,"small")
    y=txt("The other 4,094 fresh products and all 30 earlier independent products had wider intervals. The 2048-bit experiment recovered zero prime pairs.",y-13)
    foot(1,y)

    y=heading("An exact sign for the factor row")
    y=txt("OEIS A339116 orders squarefree semiprimes by their larger prime. Write t for a candidate on that axis, with √N &lt; t ≤ 2<super>k</super>−1. The larger prime lies to the right when the following residual is positive.",y-11)
    y=eq(r'$2\ln t\,\ln(N/t)-\Lambda_2(N)=2\ln(t/q)\,\ln(p/t).$',y-9)
    y=txt("The second von Mangoldt coefficient satisfies Λ₂(N) = 2 ln p ln q. Since t exceeds q, only ln(p/t) can change sign. An accurate coefficient would therefore answer any midpoint comparison whose threshold clears the numerical error.",y-10)
    y=txt("How the 48 complete searches obtained each branch",y-18,"sub")
    y=txt("The interval from √N to the largest k-bit integer contains exactly one multiple of either prime, namely p. Multiplying consecutive integers modulo N tests whether an interval contains p. We batched polynomial products to find an initial interval and refined that interval as the binary search needed more precision.",y-6)
    y=table([["96-bit experiment","First reading","Integer positions left","Midpoint probes"],
             ["Product 1","0.09851671","60,708,356,096","42"],
             ["Product 2","0.12439808","63,170,412,544","44"]],y-10,[152,99,159,108])
    y=txt("Product 1 and its first four decisions",y-18,"sub")
    y=txt("61,834,630,717,879,779,169,948,420,859 = 257,593,479,728,983 × 240,047,344,299,773.",y-5)
    y=table([["Probe","Midpoint t","Decision"],["1","265,070,338,718,656","Left"],["2","256,868,019,722,656","Right"],
             ["3","260,969,179,220,656","Left"],["4","258,918,599,471,656","Left"]],y-9,[72,250,196])
    y=txt("The first interval took 47.40 seconds and the complete refinement another 1.31 seconds on this run. The 48 paths together contain 1,098 midpoint probes, including each final equality.",y-10)
    y=txt("Scaling the interval products",y-16,"sub")
    y=txt("For an initial width W, the classical block method uses a grid on the square-root-of-W scale. Across the 4,096 full-size products, the median grid scale was about 2<super>511</super>. Counting just the binary decisions omits this cost. "+
          link("Bostan, Gaudry and Schost","https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf")+" · "+link("Kim and Cheon","https://doi.org/10.1090/S0025-5718-2014-02840-8"),y-5)
    foot(2,y)

    y=heading("Extracting the sign from ordinary zeta")
    y=txt("The same coefficient occurs in an ordinary Dirichlet series. Its value at a single index encodes the imbalance between the two prime factors.",y-11)
    y=eq(r'$\frac{\zeta^{\prime\prime}(s)}{\zeta(s)}=\sum_{n\geq1}\frac{\Lambda_2(n)}{n^s},\quad \Re(s)>1.$',y-10)
    y=eq(r'$\ln^2(p/q)=(\ln N)^2-2\Lambda_2(N).$',y-8)
    y=txt("For a 2048-bit balanced product, coefficient error 2<super>−14</super> suffices to give first-harmonic error below 1/256. Applying a Gaussian to the zeta quotient at real part 2 isolates a neighborhood of the desired coefficient.",y-11)
    y=txt("What was computed using zeta alone",y-16,"sub")
    y=table([["N","Nonnegative-height samples","Verified pair","First-reading error"],
             ["35","16,801","7 × 5","7.7 × 10<super>−12</super>"],
             ["143","68,641","13 × 11","7.8 × 10<super>−11</super>"]],y-6,[47,195,105,171])
    y=txt("Euler–Maclaurin quadrature supplied numerical coefficient estimates. Inverting the coefficient and rounding gave a candidate prime. Exact division of the original integer checked both products.",y-9)
    y=txt("A neighboring integer reveals the frequency cost",y-17,"sub")
    y=txt("In 2048-bit case 02915, N − 1 = 4r for a 2046-bit prime r. Its coefficient contributes about 1,965.21 before Gaussian weighting. To suppress this one term to 2<super>−14</super> in the raw filter requires a frequency scale τ of at least 5.8800N.",y-7)
    y=txt("We subtracted that term and certified zero coefficients at 483 of the other nearby positions. The closest unresolved position was 18 integers away. On this input τ = 0.40N then suffices for a smoothing-bias bound below 0.00001179. Evaluating the integral to that accuracy at full size remains open in this experiment.",y-8)
    y=txt("What the November proof contributes",y-16,"sub")
    y=txt("The verified Dirichlet GRH statements locate zeros in the critical strip. Combined with the explicit least-witness theorem, this supported primality checks on the four factors behind the two certificates and on r. The checked statements give no numerical cost bound for extracting Λ₂(N) at an individual index.",y-5)
    y=txt(link("MIT verification","https://math.mit.edu/~drew/grh/")+" · "+link("Lamzouri, Li and Soundararajan","https://www.math.ksu.edu/about/personal/xiannan/papers/QuaResL1ver2Sound.pdf")+" · "+link("Selberg’s symmetry formula","https://www.math.lsu.edu/~mahlburg/teaching/handouts/2014-7230/Selberg-ElemPNT1949.pdf")+" · "+link("Lagarias and Odlyzko","https://websites.umich.edu/lagarias/doc/compute.pdf"),y-12,"small")
    foot(3,y)
    c.save()


if __name__=="__main__":
    main()
