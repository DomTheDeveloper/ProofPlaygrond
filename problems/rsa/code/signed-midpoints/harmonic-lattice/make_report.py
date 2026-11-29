"""Generate the three-page reader's edition from the study figure and key results."""
from io import BytesIO
from pathlib import Path
import sys
from matplotlib import font_manager, mathtext
from matplotlib.font_manager import FontProperties
from reportlab.lib.colors import HexColor, Color
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.utils import ImageReader
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

ROOT=Path(__file__).resolve().parent
ink='#19313f'; muted='#516873'; teal='#006b70'; light='#edf3f3'; line='#ccdadd'
for tag, family, weight in [('Text','DejaVu Sans','normal'),('Bold','DejaVu Sans','bold'),('Title','DejaVu Serif','normal')]:
    pdfmetrics.registerFont(TTFont(tag,font_manager.findfont(FontProperties(family=family,weight=weight))))
pdfmetrics.registerFontFamily('Text',normal='Text',bold='Bold',italic='Text',boldItalic='Bold')
W,H=letter; L=52; R=W-L
cv=Canvas(str(Path(sys.argv[1])),pagesize=letter)
cv.setTitle('A direction test for 2048-bit semiprimes')
cv.setAuthor('Computational research note')
def para(txt,y,style='normal',x=L,w=None):
    styles={'normal':('Text',10.3,15.4,ink),'small':('Text',9,13.4,muted),
            'sub':('Bold',13.5,18,teal),'heading':('Title',25,31,ink),'kicker':('Bold',9,12,teal)}
    fn,sz,lead,col=styles[style]
    st=ParagraphStyle(style,fontName=fn,fontSize=sz,leading=lead,textColor=HexColor(col),alignment=TA_LEFT)
    obj=Paragraph(txt,st)
    wi=W-x-L if w is None else w
    _,hh=obj.wrap(wi,1000);obj.drawOn(cv,x,y-hh)
    return y-hh

def foot(i):
    cv.setStrokeColor(HexColor(line));cv.line(L,45,R,45)
    cv.setFont('Text',8.5);cv.setFillColor(HexColor(muted));cv.drawString(L,28,'Sawtooth factor search  ·  28 November 2026')
    cv.drawRightString(R,28,str(i));cv.showPage()

def formula(s,y):
    f=BytesIO();mathtext.math_to_image(s,f,prop=FontProperties(size=16),dpi=220,format='png')
    im=ImageReader(f);a,b=im.getSize();wi=min(a*72/220,R-L-22);he=wi*b/a
    cv.drawImage(im,L+9,y-he,width=wi,height=he,mask='auto')
    return y-he

def table(rows,y,widths):
    for idx,row in enumerate(rows):
        bg=teal if idx==0 else ('#f0f5f5' if idx%2 else '#ffffff')
        size=9.2;leading=13.5;cols=[];height=0
        for j,value in enumerate(row):
            st=ParagraphStyle('cell',fontName=('Bold' if idx==0 or j==0 else 'Text'),textColor=HexColor('#ffffff' if idx==0 else ink),fontSize=size,leading=leading)
            item=Paragraph(value,st);_,h=item.wrap(widths[j]-14,100);cols.append((item,h));height=max(height,h)
        height+=13
        cv.setFillColor(HexColor(bg));cv.rect(L,y-height,sum(widths),height,stroke=0,fill=1)
        left=L
        for j,(item,h) in enumerate(cols):
            item.drawOn(cv,left+7,y-6.5-h);left+=widths[j]
        cv.setStrokeColor(HexColor(line));cv.line(L,y-height,R,y-height)
        y-=height
    return y

def ext(url,label):
    return '<link href="'+url+'" color="#006b70"><u>'+label+'</u></link>'

y=para('COMPUTATIONAL NUMBER THEORY',747,'kicker')
y=para('A direction test for 2048-bit semiprimes',y-12,'heading')
y=para('One rounded L-function value identified the correct first search direction on 30 independently generated products. The full-size readings were calculated from the known prime pairs. Given only the products, the lattice recovered four deliberately conditioned pairs and zero of the 30 independent ones.',y-11)
y=para('What the experiment measured',y-21,'sub')
y=table([('Information supplied','Outcome'),('Only the product','4/4 conditioned pairs factored. A window of radius 2<super>408</super> at the midpoint was proved empty on all 30 independent products.'),('Product plus one real reading','With the reading rounded to 1/128, the midpoint test certified 18 left and 12 right. It abstained on all four conditioned pairs. The first prime-rank direction was also correct for all 24 archived cases with median bounds.'),('Product plus 205 real readings','All 30 independent pairs recovered with a five-dimensional lattice. Each later reading was rounded to 1/64.')],y-8,[164,344])
y=para('The function',y-20,'sub')
y=para('Write N = pq with p &gt; q and both primes 1024 bits long. At certain imaginary arguments the two omitted Euler factors of the principal Dirichlet L-function are complex conjugates. Their product is a real number between 0 and 4.',y-6)
y=formula(r'$D_m=\frac{L(s_m,\chi_{0,N})}{\zeta(s_m)}=2-2\cos\!\left(2\pi m\,\frac{\ln(p/q)}{\ln N}\right),\quad s_m=\frac{4\pi i m}{\ln N}. $',y-9)
y=para('For m = 1023, the curve increases over the entire allowed range of the factor ratio. At a proposed row t, replace p/q by t²/N to compute a threshold from public information. A reading above that threshold places p to the right. A reading below places p to the left. An overlapping error interval leaves the direction open.',y-13)
y=para('The first imaginary height is about 9.06. Producing this single scalar accurately and quickly from a 2048-bit product remains the first unsolved computational step.',y-9)
assert y>46,y;foot(1)

im=ImageReader(str(ROOT/'Harmonic-Sign-Map.png'));a,b=im.getSize();wi=548;he=wi*b/a
cv.drawImage(im,(W-wi)/2,755-he,width=wi,height=he)
y=para('Why the four controls were recoverable',742-he-12,'sub')
y=para('Their two primes were far apart. The difference p − q had 1022 bits in every case. The construction placed the larger prime within a 403- or 404-bit offset of the public arithmetic midpoint. Two offsets were positive and two were negative. The same five-dimensional polynomial search ran on all 34 products, with no factor inputs. The four recoveries took 0.53 to 0.61 seconds each, excluding generation and primality checks.',y-6)
y=para('A direction computed from the product alone',y-17,'sub')
y=para('For N = 29,747 the direct character-period calculation gave D<sub>7</sub> rounded to 148/128 = 1.15625. The public threshold at t = 214 was 2.53643, so the larger factor lay to the left. Two adaptive complex readings recovered p = 197 and q = 151. The period calculation scanned all 29,747 residues, and the nonunit count already reveals p + q − 1.',y-6)
assert y>46,y;foot(2)

y=para('The cost of a reading',744,'heading')
y=para('At doubled frequencies the readings obey D<sub>2m</sub> = D<sub>m</sub>(4 − D<sub>m</sub>). The corresponding cosine signs at exact dyadic scales form the reflected Gray code of log₂(p/q). Iterating the parabola also magnifies initial measurement error. The recovery calculation requests fresh readings and uses overlapping intervals to preserve the correct side under rounding.',y-11)
y=table([('Readings','What follows','Evidence'),('170','A center within N<super>1/4</super> of p','Published small-root theorem with the interval bound derived here. This endpoint is theoretical.'),('195','Seven-dimensional lattice finish','Reproduced on all six fresh independent products.'),('205','Five-dimensional lattice finish','Reproduced on all 30 independent products.'),('341','Round to an integer and verify','Reproduced on all 30 independent products.')],y-17,[74,165,269])
y=para('Each step reduces the log-ratio interval to one eighth of its width. The required heights grow exponentially in the number of steps. All 10,234 stored real readings were independently recalculated at 1,240-bit working precision. The separate modulus-only calculation used eight small products.',y-12)
y=para('Literature connected to the calculation',y-19,'sub')
refs=[
('Sam Blake reduces factor-ratio search to binary classification. The present comparison has an explicit error interval for each decision.','https://arxiv.org/abs/2308.12290','Blake, 2023'),
('Grinko and colleagues select frequencies that keep an uncertain phase on one monotone arc. Cohn and Heninger state the unknown-divisor small-root theorem.','https://arxiv.org/abs/1912.05559','Phase estimation'),
('The checked Dirichlet GRH statements locate zeros in the critical strip. The arithmetic information here comes from Euler factors on the imaginary axis.','https://math.mit.edu/~drew/grh/','MIT verification'),
('The November 2026 Cogentic and multilevel-descent manuscripts report subexponential general factoring bounds. Neither manuscript supplies a fast evaluator for this scalar.','https://raw.githubusercontent.com/google-research/google-research/master/cogentic_research_papers/integer_factorization/README.md','Cogentic')]
for i,(tt,url,ll) in enumerate(refs):
    links=ext(url,ll)
    if i==1:links+=' · '+ext('https://conference.iiis.tsinghua.edu.cn/ICS2011/content/paper/9.pdf','Small roots')
    if i==3:links+=' · '+ext('https://crypto.sjtu.edu.cn/factoring.pdf','Multilevel descent')
    y=para(tt+' '+links,y-7,'small')
assert y>48,y;foot(3)
cv.save()
