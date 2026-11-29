# Proofs for the spectral comparisons and lattice certificates

Throughout, \(N=pq\) with distinct odd \(k\)-bit primes \(p>q\). For the 2048-bit statements \(k=1024\) and \(N\ge 2^{2047}\). Put \(z=\log_2(p/q)\), \(\ell=\log_2 N\), and \(U=2^k-1\).

## The Gray code in the direction signs

Let \(f>0\), \(y=2\pi f/\ln2\), and \(A=\pi f\ell\). Expanding the omitted Euler factors gives
\[
 e^{iA}F_N(iy)=2\cos A-2\cos(\pi fz).
\]
In exact arithmetic the left-hand side is real. More generally,
\[
 C_f=\cos(\pi fz)=\cos A-\tfrac12\Re[e^{iA}F_N(iy)].
\]
An absolute complex error \(\epsilon\) in \(F_N\) causes at most \(\epsilon/2\) error in \(C_f\). For \(f=1\), both prime logarithms have the same integer part. The identity \(e^{iA}F_N=-4\sin(\pi\log_2p)\sin(\pi\log_2q)\) shows that \(C_1=\cos A+|F_N|/2\). The fixed-height argument of the complex number is already determined by \(N\).

Write \(z=.b_1 b_2\ldots\) in binary and set \(b_0=0\). At \(f=2^j\),
\[
 {\bf1}\{C_{2^j}<0\}=b_j\mathbin{\oplus} b_{j+1}\qquad(j\ge0).
\]
Indeed, the sign of the cosine is \((-1)^{\lfloor 2^jz+1/2\rfloor}\). Adding \(1/2\) flips the parity of \(\lfloor 2^jz\rfloor\) exactly when the next digit is one. A tie would imply \(p^a=2^b q^a\) for suitable positive integers, impossible for distinct odd primes. Taking successive XORs of the sign bits reconstructs the ordinary binary digits. In 30 independent products all 30,660 tested signs followed this identity, with 142 having magnitude at most \(1/128\). A raw sign close to zero can be lost under rounding. [Gray-code map](Dyadic-Gray-Map.png)

## Making each measurement real

Take \(f'=2m/\ell\) for an integer \(m\). Then \(A=2\pi m\), \(N^{-iy}=1\), and
\[
 D_m=F_N(4\pi i m/\ln N)=2-2C_{f'}=4\sin^2(2\pi m\log_Np).
\]
This proves the real range and the doubling law in the report. At the first step \(f=1\) and \(m=1023\) for every full-size input. Since \(2m=2046<\ell\) and \(z<1\), the phase of every admissible row is strictly below \(\pi\).

When \(f\) is any requested target, set \(m=\lfloor f\ell/2\rfloor\). Then \(|f'-f|<2/\ell\). The cosine is Lipschitz with constant \(\pi z\) in frequency. Rounding \(D_m\) to the nearest \(1/64\) therefore gives
\[
 \left|1-\frac{\widehat D_m}{2}-C_f\right|
 \le \frac1{256}+\frac{2\pi}{2047}<0.00698.
\]
The interval search below allows a total error of \(1/125=0.008\). This leaves room for the public arithmetic, including the choice between adjacent harmonics very near a rounding boundary. A sample is a single integer from 0 through 256 after scaling. With factors known the formula evaluates it to fixed absolute accuracy using arithmetic polynomial in the bit lengths of \(N\) and \(m\). A promised exact nearest-grid answer at a tie is unnecessary for the mathematics.

## One eighth of the old width per reading

Suppose \([a,b]\subset[0,1]\) contains \(z\), with \(w=b-a\). If \(a<w\), take \(f=1/b\). Then \(fa,fb\) lie in \([0,1]\), and \(fw=w/b\in(1/2,1]\). Otherwise put \(h=\lfloor a/w\rfloor\ge1\) and \(f=h/a\). The interval of phases in half-turns is \([h,h+fw]\), where \(1/2\le fw\le1\). Multiplication by \((-1)^h\) orients the measured cosine to be decreasing in \(z\). Set \(h=0\) in the first case.

For any observed oriented score, intersect its error band of radius \(e=1/125\) with \([-1,1]\) and invert the cosine on the specified half-wave. Two angles in \([0,\pi]\) differing by \(d\) have cosine separation at least \(1-\cos d\), as follows by subtracting their cosines. The resulting candidate interval has width relative to \(w\) at most
\[
 \frac{2}{\pi}\arccos(1-2e)<0.114035<15/128.
\]
Here 0.114035 is rounded upward. Place the next interval on a grid spaced \(w/128\). Rounding its left endpoint down and taking length \(w/8=16w/128\) covers every candidate. Clamp to the last possible interval if the right edge would exceed \(b\). This proves containment by induction independently of the true factors. A finite implementation can enlarge the inverted interval slightly before rounding. The numerical decoders carry a \(10^{-10}w\) outward pad on both endpoints in addition to the margin in \(e\).

The \(r\)-th reading uses \(2^{3(r-1)-1}\le f\le 2^{3(r-1)}\). After \(r\) readings \(w=2^{-3r}\). For the nearest integer \(t_c\) to the row estimated at the log-interval center,
\[
 |p-t_c|\le U(2^{w/4}-1)+\tfrac12 < \frac{U w}{5}+\tfrac12.
\]
The inequality follows from convexity on \(0\le w\le1\) and \(2^{1/4}-1<1/5\). For \(r=341\) the exact odd factor follows by rounding and checking nearby integers.

For \(r=170\), the error is less than \(2^{514}/5+1/2<2^{2047/4}\le N^{1/4}\). The second inequality follows, for example, from \(2^{-1/4}>0.84\). Apply the small-root theorem to \(x+t_c\) and a divisor \(p\ge N^{1/2}\). Exact division verifies the result. This is a uniform *reading count* for the promised inputs. The cost of producing each large-modulus reading is separate. [Theorem 1.1](https://conference.iiis.tsinghua.edu.cn/ICS2011/content/paper/9.pdf)

## A checkable certificate around any prescribed row

Take \(X>0\) and center \(t\). For \(m\ge1\) let \(d=2m+1\). For \(i=0,\ldots,d-1\), set \(e_i=\min(i,m)\) and form
\[
 N^{m-e_i}x^{i-e_i}(x+t)^{e_i}.
\]
Multiply the coefficient in column \(j\) by \(X^j\). The resulting triangular integer lattice has determinant \(N^{m(m+1)/2}X^{d(d-1)/2}\). If \(p\) divides \(N\), substituting \(x_0=p-t\) into any polynomial in the basis gives a multiple of \(p^m\).

If \(H(x)=\sum c_jx^j\) comes from this lattice and \(\sum |c_j|X^j<N^{m/2}\), every qualifying \(x_0\in[-X,X]\) is an integer root of \(H\). Indeed, \(|H(x_0)|<p^m\) and \(p^m\) divides \(H(x_0)\). Multiple polynomials may be intersected by taking their gcd over the rationals. The supplied verifier checks Taylor coefficients of \(H\) at \(-t\) for divisibility by \(N^{m-j}\) for \(0\le j<m\). It then checks the integer size inequality, computes common roots and divides \(N\) exactly. Verifying a saved certificate requires no trust in the LLL implementation or in the factor answer key.

The standard LLL length bound at parameter \(3/4\), followed by Cauchy–Schwarz, guarantees at least one such polynomial if
\[
 X < N^{m/(4m+2)}\big(2^{m/2}\sqrt{2m+1}\big)^{-1/m}.
\]
The exponents \(1/6,1/5,3/14,\ldots\) increase to \(1/4\). These exponents measure the **allowable error in an approximate factor**, a different quantity from the exponent of a general factoring algorithm's runtime.

| Lattice dimension | Exponent for the radius | Radius chosen at 2048 bits | Adaptive readings sufficient |
| ---: | ---: | ---: | ---: |
| 3 | \(1/6\) | \(2^{339}\) | 229 |
| 5 | \(1/5\) | \(2^{408}\) | 205 |
| 7 | \(3/14\) | \(2^{437}\) | 195 |
| 19 | \(9/38\) | \(2^{483}\) | 180 |

The first three rows have numerical certificates. In the last row \(2047(9/38)-(4.5+\tfrac12\log_2 19)/9>484\). The center after 180 readings has error below \(2^{484}/5+1/2<2^{483}\), so both inequalities are explicit. At the theoretical 170-reading endpoint we used the more general small-root theorem.

## Quantifying proximity even when direction remains open

At each of the 30 independent centers the five-dimensional certificate proves \(|p-t|\ge X+1\) for \(X=2^{408}\). Write \(r=\lceil\sqrt N\rceil\). Since \(|\ln p-\ln t|\ge |p-t|/U\), the ordinary first cosine satisfies
\[
 |\cos(\pi z)-\cos(\pi z_t)|\ \ge\
 2\min(z_t,1-z_t)|z-z_t|.
\]
This follows from the sine product for the difference of cosines and \(\sin(\pi u)\ge2\min(u,1-u)\) on \([0,1]\). For these inputs we verified \(t^8<8N^4\), so that \(z_t<3/4\). Using \(\ln2<1\) and \(z_t\ge 2(t-r)/U\) gives the entirely public lower bound
\[
 \frac{(X+1)\min(8(t-r),U)}{U^2}.
\]
Its rounded-down power of two ranged from \(2^{-619}\) to \(2^{-616}\) across the products. It bounds the unknown distance from the threshold using \(N\) alone. The separate product \(D_m\) measurements provide the side when their error band clears the appropriate threshold.

Finally, \(|\partial C_f/\partial z|\le\pi |f|\). With bounded frequency and a fixed allowed error, close continuous ratios can yield overlapping measurement bands. The logistic recurrence \(D_{2m}=4D_m-D_m^2\) supplies no additional independently measured bits. This sensitivity statement concerns recovery of a continuous phase from noisy readings. Integer divisibility may provide additional information, as the certified windows demonstrate.
