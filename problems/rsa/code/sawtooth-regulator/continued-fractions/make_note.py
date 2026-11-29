"""Build the accompanying four-page note from the public results."""
from pathlib import Path
import json,sys
from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import PageBreak,Paragraph,SimpleDocTemplate,Spacer,Table,TableStyle

HERE=Path(__file__).resolve().parent
OUT=Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'Continued-fraction-witnesses.pdf'
FONTS=Path('/usr/share/fonts/truetype/dejavu')
for name,file in [('Text','DejaVuSans'),('Bold','DejaVuSans-Bold'),
                  ('Display','DejaVuSerif-Bold'),('Math','DejaVuSerif')]:
    pdfmetrics.registerFont(TTFont(name,str(FONTS/(file+'.ttf'))))
pdfmetrics.registerFontFamily('Text',normal='Text',bold='Bold',italic='Text',boldItalic='Bold')
ink,accent,muted='#1f2b36','#155d5a','#455b64'
def style(label,font,size,leading,col=ink,align=0):
    return ParagraphStyle(label,fontName=font,fontSize=size,leading=leading,
                          textColor=colors.HexColor(col),alignment=align)
title=style('T','Display',23.5,29)
body=style('B','Text',10.65,15.8)
little=style('S','Text',9.35,13.6,muted)
sub=style('H','Bold',12.05,16,accent)
eq=style('E','Math',12,16.7,accent,TA_CENTER)
cell=style('C','Text',9.25,12.4)
th=style('TH','Bold',8.65,11.5,accent)
story=[]
def para(s,sty=body,gap=6):
    story.extend((Paragraph(s,sty),Spacer(1,gap)))
def head(s): para(s,sub,3)
def page(s):
    if story:story.append(PageBreak())
    para(s,title,10)
def table(rows,widths):
    t=Table([[Paragraph(str(v),th if i==0 else cell) for v in row] for i,row in enumerate(rows)],
            colWidths=widths,hAlign='LEFT')
    t.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,0),colors.HexColor('#e5f0ee')),
                           ('ROWBACKGROUNDS',(0,1),(-1,-1),[colors.white,colors.HexColor('#f4f8f7')]),
                           ('LINEBELOW',(0,0),(-1,0),.55,colors.HexColor('#92b2ae')),
                           ('VALIGN',(0,0),(-1,-1),'MIDDLE'),('LEFTPADDING',(0,0),(-1,-1),6),
                           ('RIGHTPADDING',(0,0),(-1,-1),6),('TOPPADDING',(0,0),(-1,-1),4),
                           ('BOTTOMPADDING',(0,0),(-1,-1),4)]))
    story.extend((t,Spacer(1,8)))
def read(s):return json.loads((HERE/(s+'.json')).read_text())
def url(h,s):return '<link href="'+h+'" color="'+accent+'"><u>'+s+'</u></link>'

bench={o['label']:o for o in read('plain-convergents')}
score={o['label']:o for o in read('scoring')}
prefix=read('prefix-number-15')['runs']
page('Factoring a structured family at 2048 bits')
para('A search given only the product recovered both 1024-bit primes on all nine constructed inputs. Three independently generated semiprimes and the supplied number 15 yielded no factor. All 24 primes used to construct the comparison products have verified ECPP certificates.')
head('What the public algorithm found')
rows=[['Bits in hidden a','Hidden sign s','Convergent position','Median search, ms','Bits in factor gap']]
for w in [96,128,192,256,320,384,448,464,480]:
    label=f'structured-{w}'
    c=score[label]
    g=int(c['q'])-int(c['p'])
    timing=bench[label]
    rows.append([w,c['s'],timing['position'],f'{1000*timing["median_seconds"]:.2f}',g.bit_length()])
table(rows,[95,87,109,104,105])
para('The timings are medians of seven calls per input, with a gcd at every convergent. They exclude input generation, primality proving and direction decoding. The search reads only the product.',little)
head('The relation built into the nine products')
para('The smaller prime p, larger prime q, and hidden coprime positive integers a and v satisfy')
para('p v² − q a² = s,     s ∈ {−2, −1, 1, 2}.',eq)
para('The fraction pv/a is exceptionally close to √N. A continued-fraction numerator therefore carries p as a divisor. The solver takes gcds with the public N. Its input contains none of a, v, s, p or q. The congruence built into the generator accounts for the successful controls.')
head('How this supplies a tooth direction')
para('Once the gcd gives q, every comparison against an integer threshold for the larger prime is exact. The receipts include each left/right decision from ceil(√N) through 2¹⁰²⁴ − 1. A prime-rank bisection uses its own thresholds. The searches produced no certified interior comparison for number 15.',little,0)

page('Why ordinary convergents suffice')
para('Let d = gh with odd g &lt; h and assume g v² − h a² = s ∈ {±1, ±2} with positive coprime a,v and gcd(a,g) = 1. Put b = gv. With ξ = √d the approximation satisfies')
para('a² |b/a − ξ| = |s| / (v/a + √(h/g)).',eq)
para('For |s| = 1 the right side is below 1/2, so Legendre’s criterion makes b/a an ordinary convergent. Here v ≥ a follows from h &gt; g. Mollin’s Theorem 1 identifies the fundamental solutions in both sign cases with the central convergent. [1]')
head('The borderline case |s| = 2')
para('Both a and v are odd. For a &gt; 1, v &gt; a. Start with c₀ = (v − a)/2 and u₀ = (ha − gv)/2. Then bc₀ − au₀ = s/2. Subtract the same integer multiple of (b,a) from (u₀,c₀) to get 0 &lt; c &lt; a and bc − au = s/2. The fraction u/c is the Farey parent of b/a on the side containing ξ.')
para('The distance from b/a to the mediant (b+u)/(a+c) is 1/[a(a+c)]. Because c ≤ (v−a)/2 and ξ &gt; g, one has 2g(a+c) ≤ g(a+v) &lt; gv+aξ. Thus ξ lies strictly between b/a and this mediant. This interval is the continued-fraction cylinder on that side of b/a, proving b/a is an ordinary convergent. For a = 1 and v ≥ 3, Legendre already applies. The case a = v = 1, h = g+2 gives b = floor(√d).')
head('Computing the gcd without building the numerator')
para('Write Hᵢ/Kᵢ for the ith convergent of √d and Qᵢ₊₁ for its positive complete-quotient denominator. For d = mN the identity below gives the same prime divisors in gcd(Hᵢ,N) and gcd(Qᵢ₊₁,N). The implementation batches the shorter Q values. [1]')
para('Hᵢ² − d Kᵢ² = (−1)ⁱ⁺¹ Qᵢ₊₁.',eq)
head('The integral condition behind the search')
para('For a primitive pair b,a let e = b² − da². The norm-one element has coordinates x = (b²+da²)/e and y = 2ab/e. Both are integers exactly when e divides 2b. Since gcd(e,b) = gcd(d,b), this implies |e| is gcd(d,b) or twice that value. For odd squarefree d, p | b is equivalent to x ≡ −1 (mod p) at each p | d. Choosing the global sign exchanges the two complementary ramified divisors.',little)
head('What extra local precision can encode')
para('For M = Nʲ, odd N dividing d, and any t modulo M, the following pair has norm one and x ≡ 1 (mod N). Conversely every norm-one pair with this scalar sign has the unique parameter t = y/(x+1) modulo M.')
para('x = (1+dt²)/(1−dt²),       y = 2t/(1−dt²).',eq)
para('Every denominator here is invertible on the specified sign branch. Thus an arbitrary choice of a local parameter can change higher digits while preserving the sign. The search above imposes an independent requirement on the size of an integral representative. Across 4,731 small semiprime fields and twists, all 620 primitive witnesses found at a ≤ 40 occurred at ordinary convergents.',little,0)

page('What number 15 rules out')
para('For number 15 the product of the first 5,000,000 untwisted Q values had gcd 1 with N. A second implementation computed the product of the actual convergent numerators modulo N and verified the signed-square identity for the entire prefix. A scaled integer interval certified the bit length of the last denominator.')
rows=[['Radicand','Consecutive positions','Bits in last denominator','Product gcd']]
for o in prefix:
    rows.append(['N' if o['m']==1 else str(o['m'])+'N',f'{o["checked"]:,}',f'{o["denominator_lower_bits"]:,}',o['product_gcd']])
table(rows,[92,143,164,101])
para('Every shorter denominator belonging to a convergent has already been tested. For m = 1 any smaller-prime witness of the type on page 2 therefore has a denominator with at least 8,563,173 bits, if it exists. This is a lower bound for this particular representation.')
head('Testing the old relations over the rationals')
ex=read('exact-pool')
para(f'All {ex["rows"]:,} previously collected rows were reconstructed with exact rational coordinates in their quadratic fields. On each of {ex["distinct_residuals"]:,} distinct residual values, every normalized element agreed up to global sign and conjugation. Both conjugates actually appeared for {ex["residuals_with_both_conjugates_after_fixing_scalar_sign"]:,} residuals. The 70 unit-residual rows gave exactly ±1. Extra precision cannot distinguish identical scalar coordinates. The November 26 descent bound uses a different distribution of defining polynomials. [4]')
head('Testing the analytic proposal at distant positions')
para('From the archived cutoff 2²⁰, the hR interval is approximately [7.48 × 10³⁰⁷, 1.42 × 10³⁰⁸]. Three ladders used its endpoints and geometric center, testing neighborhoods around their successive halvings. In 2,998 neighborhoods the scan checked 386,742 local positions and found no factor. The intervals between neighborhoods remain untested.')
para('A separate search covered every integer offset within each of 387,456 affine pencils. If its norm form is A+2Bk+Ck² with B²−AC=d, put W=B+Ck. Integrality requires the norm to divide 2W. For W ≠ 0 this traps |W| within |C| of √(d+C²), giving at most three integer k per sign. W=0 adds at most one candidate. Every pencil therefore costs at most seven offset tests. No polynomial bound is known here for how many pencils a wide midpoint needs.',little,0)

page('How frequently can a short witness exist?')
para('Choose a product uniformly among the 2048-bit products of two distinct 1024-bit primes. Put X = 2¹⁰²³ and H = 2⁵¹². The event being bounded is the existence of any primitive witness with 1 ≤ a ≤ H. There is no independence or random-norm assumption.')
head('One quadratic field')
para('For m = 1 and p &lt; q, one has v &lt; 2a. For each a, v and s, the smaller prime p occupies a single residue class modulo a², and q is then determined. At most 1 + X/a² integers from [X,2X) can occupy that class. Summing over the four signs and magnitudes gives the following upper bound on the number of products with a witness.')
para('4H(H+1) + 8X(1 + log H).',eq)
para('Rosser–Schoenfeld, Corollary 1, gives more than X/10,000 primes in [3X/2, 2X). Every product of two of them has 2048 bits. Thus the comparison population exceeds X²/(3 × 10⁸). Dividing the two counts bounds the probability by 2⁻⁹⁸³. [2]')
head('Allowing every odd squarefree multiplier up to one million')
para('Write m = δh and suppose the smaller ramified divisor is δt and its complement hu, where {t,u} = {p,q}. The witness equation is δt v² − hu a² = s. Then v &lt; 2a√(h/δ). In a primitive witness, δv² is invertible modulo h a². Indeed, a is coprime to δv, and any odd prime common to h and v would divide s. Thus t occupies one class modulo h a².')
para('Let M = 10⁶. Summing the count over all δ dividing every m ≤ M uses two estimates. The sum of √m/δ is at most 2M√M. The sum of τ(m)/√m is at most 2√M(1+log M), where τ counts divisors. Both follow by writing m as a product and summing positive terms. Counting all ordered witnesses also bounds the number of distinct products.')
para('The resulting probability is below <b>2⁻⁹⁶⁰</b>, even allowing the choice of multiplier to depend on N. The threshold H, range M, coprimality with N, and integral witness equation are essential to the claim. Larger witnesses and other kinds of midpoint information remain possible.')
head('Primary sources')
para('[1] R. A. Mollin (2005), Theorem 1 and identities (3)–(10). '+url('https://www.maths.tcd.ie/EMIS/journals/AMUC/_vol-74/_no_2/_mollin/mollinrea.pdf','Norm form equations and continued fractions.'),little,2)
para('[2] J. B. Rosser and L. Schoenfeld (1962), Corollary 1. '+url('https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf','Approximate formulas for some functions of prime numbers.'),little,2)
para('[3] PARI/GP. '+url('https://pari.math.u-bordeaux.fr/dochtml/ref/Arithmetic_functions.html','ECPP certificate format and verification.'),little,2)
para('[4] The KeyBreak Cryptanalysis Agent (November 26, 2026), Theorem 1.2 and Section 3. '+url('https://crypto.sjtu.edu.cn/factoring.pdf','Provable Integer Factorization via Multilevel Descent.'),little,0)

def frame(c,doc):
    c.setFont('Text',8);c.setFillColor(colors.HexColor(muted))
    c.drawString(55,763,'COMPUTATIONAL NUMBER THEORY')
    c.drawRightString(557,763,'November 28, 2026')
    c.setStrokeColor(colors.HexColor('#a8c1bc'));c.line(55,754,557,754)
    c.drawString(55,27,'Continued fractions and hidden quadratic relations')
    c.drawRightString(557,27,str(doc.page))

doc=SimpleDocTemplate(str(OUT),pagesize=letter,leftMargin=55,rightMargin=55,topMargin=52,bottomMargin=43,
                      title='Factoring a structured family at 2048 bits')
doc.build(story,onFirstPage=frame,onLaterPages=frame)
