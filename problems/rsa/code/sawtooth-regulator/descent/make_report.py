"""Typeset the research note from the verified receipts (requires ReportLab and DejaVu fonts)."""
import json
import sys
from pathlib import Path

from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import PageBreak, Paragraph, SimpleDocTemplate, Spacer, Table, TableStyle


HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'Quadratic-descent.pdf'
FONT = Path('/usr/share/fonts/truetype/dejavu')
for label,name in [('Ser','DejaVuSerif'),('SerB','DejaVuSerif-Bold'),
                   ('Sans','DejaVuSans'),('SansB','DejaVuSans-Bold')]:
    pdfmetrics.registerFont(TTFont(label,str(FONT/(name+'.ttf'))))
pdfmetrics.registerFontFamily('Sans',normal='Sans',bold='SansB',italic='Sans',boldItalic='SansB')
pdfmetrics.registerFontFamily('Ser',normal='Ser',bold='SerB',italic='Ser',boldItalic='SerB')
ink,blue,light,muted = '#202c39','#154e69','#eaf2f4','#485d6b'
def style(name,font,size,leading,color=ink,alignment=0):
    return ParagraphStyle(name,fontName=font,fontSize=size,leading=leading,
                          textColor=colors.HexColor(color),alignment=alignment)
title=style('Title','SerB',23,29)
h2=style('H2','SansB',12.0,16.0,blue)
body=style('Body','Sans',10.9,16.5)
small=style('Small','Sans',9.6,14.0,muted)
equation=style('Eq','Ser',12.0,17.5,blue,TA_CENTER)
tcell=style('Cell','Sans',9.2,13.1)
thead=style('Thead','SansB',8.75,12.0,blue)
story=[]
def paragraph(value,fmt=body,space=6):
    story.extend((Paragraph(value,fmt),Spacer(1,space)))
def heading(value):
    paragraph(value,h2,3)
def table(rows,widths):
    cells=[[Paragraph(str(c),thead if i==0 else tcell) for c in row] for i,row in enumerate(rows)]
    tab=Table(cells,colWidths=widths,hAlign='LEFT')
    tab.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,0),colors.HexColor(light)),
                            ('LINEBELOW',(0,0),(-1,0),0.6,colors.HexColor('#a4bac4')),
                            ('ROWBACKGROUNDS',(0,1),(-1,-1),[colors.white,colors.HexColor('#f7f9fa')]),
                            ('LEFTPADDING',(0,0),(-1,-1),6),('RIGHTPADDING',(0,0),(-1,-1),6),
                            ('TOPPADDING',(0,0),(-1,-1),5),('BOTTOMPADDING',(0,0),(-1,-1),5),
                            ('VALIGN',(0,0),(-1,-1),'MIDDLE')]))
    story.extend((tab,Spacer(1,9)))
def read(name):
    return json.loads((HERE/(name+'.json')).read_text())
def page(value):
    if story: story.append(PageBreak())
    paragraph(value,title,10)
def link(url,name):
    return '<link href="'+url+'" color="'+blue+'"><u>'+name+'</u></link>'

big=read('adaptive-2048')
before,after=big['combined_before'],big['combined_after']
assert before['all_dependencies_trivial'] and after['all_dependencies_trivial']
page('Multilevel descent for number 15')
paragraph('The descent recovered both primes on five control inputs up to 112 bits. The 2048-bit number remains unfactored. On that input, exact arithmetic explains why every product of rows in one finite search pool gives a trivial congruence of squares.')
heading('Verified control factorizations')
rows=[['Input length','Smaller prime','Larger prime','Search setting']]
for bits in [48,56,80,104,112]:
    name=f'joined-{bits}' if bits<100 else f'deep-{bits}-m1'
    c=read(name)['certificate']
    p,q=sorted([c['factor'],c['other']])
    rows.append([f'{bits} bits',f'{p:,}',f'{q:,}','Joined' if bits<100 else 'Larger budget'])
table(rows,[70,152,152,126])
paragraph('Each run starts with the product and public search parameters. The independent checker reconstructs the contributing convergents, verifies the nontrivial square root of 1, and checks recursive primality certificates for both outputs.',small)
heading('Four runs on the 2048-bit input')
rows=[['Multiplier m','Search','Norms checked','Completed rows','Parity rank']]
for name,label in [('deep-2048-m1','Convergents'),('deep-2048-m29','Convergents'),
                   ('offset-2048-m1','Offset pairs'),('offset-2048-m29','Offset pairs')]:
    data=read(name)
    rows.append([f'{data["multiplier"]}',label,f'{data["proposals"]:,}',f'{data["closed_submissions"]:,}',str(data['parity_rank'])])
table(rows,[82,114,101,112,91])
paragraph('Across these runs, 935 completed rows all reduced to the same signed square class and root, up to global sign. The bound for small primes was 6,500. The second twist uses 29 ≡ 5 (mod 8) and (29/N) = +1. Trials overlap, so the counts do not estimate an independent success probability.',small)
heading('What the November 26 result gives')
paragraph('The KeyBreak preprint states an expected L<sub>N</sub>[1/3, 2.97] bound under Dirichlet GRH. Its estimates average over a specified distribution of defining polynomials and track the prime ideals introduced by earlier queries. The bound is subexponential and supplies no finite running time for these tests. [1]')

page('Which part transfers to the quadratic field?')
heading('A direct substitution fails at the derivative')
paragraph('Let N = pq with distinct odd primes and d = mN with m coprime to N. The squarefree part d₀ of d contains both p and q. If an irreducible quadratic f(X) = AX² + BX + C generates ℚ(√d), its integer discriminant is Δ = d₀v² for an integer v. Thus N divides Δ. At any root t modulo N,')
paragraph('f′(t)² = Δ + 4Af(t) ≡ 0  (mod N).',equation)
paragraph('Squarefreeness forces f′(t) ≡ 0 (mod N). Appendix E.1 of the preprint requires an invertible derivative and an odd degree at least three. Even a larger field containing ℚ(√d) cannot supply a simple root modulo p of a defining polynomial whose leading coefficient is a p-adic unit. Hensel lifting would embed that field into ℚₚ, but vₚ(d) = 1 precludes a square root of d there. [1]')
heading('A cofactor can be carried exactly')
paragraph('For a residual r with a known s² ≡ d (mod r), the next search uses the integral binary quadratic form')
paragraph('Norm(ru + (s − √d)v) / r = ru² + 2suv + [(s² − d)/r]v².',equation)
paragraph('Its discriminant is 4d at every level. Continued fractions produce X² − dY² = ±rSc, with S supported on the small primes and a verified square root of d modulo the next residual c. Two coprime parents r₁,r₂ can be forced into a single request by combining their roots modulo r₁r₂ via the Chinese remainder theorem. Both relative signs are available. Reducing this larger ideal supplies a new row. These are constructive operations in the prescribed field.')
paragraph('Biasse and Jacobson combine partial relations in their fixed-field regulator algorithm. Here the final test asks directly for a nontrivial modular square root of 1. [2]',small)
heading('Projecting an odd-degree polynomial')
paragraph('An auxiliary monic polynomial f may still have a simple modular root t. If f(t) ≡ 0 (mod d) and f(t + √d) = A + B√d, then β = f(t + √d)/√d = B + (A/d)√d is integral, with B ≡ f′(t) (mod d). Adding a multiple of (X − t)² − d leaves β unchanged. The quadratic projection depends only on the linear remainder.')
paragraph('On number 15, all 96 sampled irreducible Eisenstein polynomials had unit derivative. After stripping primes through 6,500, the smallest residuals by degree 3, 5 and 7 were respectively 4,042, 8,131 and 12,251 bits. This tests one explicit projection and family of polynomials. It supplies no estimate for other projections.',small)

page('An exact audit of the collected relations')
paragraph('Write an anchored relation as z² ≡ a c (mod N). Here a is a signed squarefree integer supported on the small primes, c is the full residual, and z is normalized up to sign. The following test can determine all products of rows that yield a rational square without factoring the large residuals.')
heading('Why a residual can be forced to occur an even number of times')
paragraph('For each distinct numeric c &gt; 1, compute gcd(c, ∏ c′) over the other distinct residuals c′. Repeatedly divide out all prime powers of c that share a prime with that gcd. If the remaining integer is nonsquare, some prime occurs to odd exponent in c and occurs in no other residual or small coefficient. In any product whose right-hand side is a rational square, that c must therefore occur an even number of times. This conclusion uses exact gcds and an integer square test. [3]')
paragraph('For every audited pool here, every repeated c had the same normalized pair (a, ±z). Two occurrences therefore give only a globally trivial square after c and a are canceled. Rows with c = 1 also normalized to a = z = 1. Together these checks exhaust the ordinary rational congruences of squares generated by the pool.')
rows=[['Pool on number 15','Rows','Distinct c &gt; 1','With a shared prime','Min. private bits¹']]
for name,data in [('One inherited cofactor',read('cofactor-audit-2048')),('Two by CRT',read('two-parent-2048')),
                  ('Both pools together',before),('After adaptive descent',after)]:
    rows.append([name,f'{data["atomic_rows"]:,}',f'{data["distinct_nonunit_cofactors"]:,}',
                 f'{data["cofactors_with_shared_factors"]:,}',str(data['minimum_unshared_bits'])])
table(rows,[135,62,90,114,99])
paragraph('¹ Least bit length of the part unique to a residual after all prime powers shared with other residuals were removed. The last two rows are cumulative. The four rows of this table cannot be added.',small)
heading('The adaptive pass')
paragraph('The one-parent pool uses 12 anchors per field. The two-parent pool uses 90 oriented CRT targets per field and checks 128 reduced continued-fraction positions each. The adaptive pass then targets the actual unmatched parts of 12 previously split cofactors per field. It carries forward every factor removed from the parent and checks the complete modular identity again.')
short=[big['adaptive'][str(m)] for m in (1,29)]
if 'short_normalized_to_one' in short[0]:
    total_short=sum(x['child_at_most_128_bits'] for x in short)
    trivial_short=sum(x['short_normalized_to_one'] for x in short)
    assert total_short==trivial_short==sum(x['short_equal_carried'] for x in short)
    paragraph(f'The smallest local children were {short[0]["min_child_bits"]} and {short[1]["min_child_bits"]} bits respectively. All {total_short} children at most 128 bits equaled the factor carried from the parent. Restoring it gave the trivial unit row in every case. The completed pool supplied no sawtooth direction.',small)

page('A bound for one random square')
paragraph('Suppose R is uniform among the invertible squares modulo N. A proposed shortcut writes R ≡ u/v (mod N) with coprime integers |u|, v ≤ H and v &gt; 0. It then uses known rational square classes supported on a set of primes P. Even granting every such class for both signs, the probability that any fraction of this form works is at most')
paragraph('(8H / φ(N)) × ∏<sub>p ∈ P</sub> (1 + 2/√p).',equation)
heading('Counting the possible fractions')
paragraph('A signed squarefree class with absolute value a requires |u| = b x² and v = c y² with bc = a. Coprimality assigns each prime in a to exactly one side. For one assignment, there are at most H/√a choices for x,y. Summing over assignments and subsets of P gives H∏(1 + 2/√ℓ) per sign. There are φ(N)/4 unit squares for a semiprime with distinct odd prime factors. Dividing the count by this total gives the displayed bound.')
paragraph('Here H = ⌊√N⌋. A fixed-field residual norm can involve a small odd prime ℓ only if d is a square modulo ℓ, including zero. The exact membership test produced the following results. All bounds round outward using integer arithmetic.')
cover=read('coverage-2048')['cases']
rows=[['Allowed prime support','Number of primes','Strict upper bound']]
for label,key in [('Observed class +1 only','observed_trivial_class'),('Norms in the field with m = 1','field_m1'),
                  ('Norms in the field with m = 29','field_m29'),('Combined prime supports','union_support'),
                  ('Every prime through 6,500','all_base_primes')]:
    c=cover[key]
    rows.append([label,c['number_of_primes'],f'2<super>−{c["strict_upper_power_of_two"]}</super>'])
table(rows,[242,119,139])
paragraph('This is an upper bound for one uniform public square represented by one short fraction. Adaptive combinations of multiple public squares and full recursive descent have additional possibilities. The measurements and bound do not establish a lower bound for factoring.',small)
heading('Primary sources')
paragraph('[1] The KeyBreak Cryptanalysis Agent, November 26, 2026. Theorem 1.2, Sections 3 and 6, and Appendix E. '+link('https://crypto.sjtu.edu.cn/factoring.pdf','Provable Integer Factorization via Multilevel Descent.'),small,3)
paragraph('[2] J.-F. Biasse and M. J. Jacobson, Jr. Large-prime relations and batch smoothness in a prescribed field. '+link('https://arxiv.org/abs/1005.0205','Practical improvements to class group and regulator computation of real quadratic fields.'),small,3)
paragraph('[3] D. J. Bernstein. Journal of Algorithms 54 (2005), 1–30. '+link('https://doi.org/10.1016/j.jalgor.2004.04.009','Factoring into coprimes in essentially linear time.'),small,0)

def frame(c,doc):
    c.setFont('Sans',8)
    c.setFillColor(colors.HexColor(muted))
    c.drawString(55,762,'COMPUTATIONAL NUMBER THEORY')
    c.drawRightString(557,762,'November 28, 2026')
    c.setStrokeColor(colors.HexColor('#b6c9d1'))
    c.line(55,753,557,753)
    c.drawString(55,28,'Multilevel descent in a prescribed real quadratic field')
    c.drawRightString(557,28,str(doc.page))

doc=SimpleDocTemplate(str(OUT),pagesize=letter,leftMargin=55,rightMargin=55,topMargin=53,
                      bottomMargin=46,title='Multilevel descent for number 15',author='Computational research note')
doc.build(story,onFirstPage=frame,onLaterPages=frame)
