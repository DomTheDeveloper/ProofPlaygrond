# Shared Distance Geometry and Certified Localization
## Common normalized curves and intersections of admissible sets

**Date:** December 1, 2026  
**Status:** Complete elementary mathematical note; computational efficiency and research novelty are not established.

### Abstract

Weighted reciprocal functions share a normalized geometry even when their coefficient pairs are different. We prove this normalization, distinguish common discriminants from integral representability, and state the precise logical relationship between direction, distance bounds, admissible regions, and uniqueness certificates. These results concern algebraic identities and set-theoretic correctness; they do not supply an efficient algorithm for obtaining the certificates.

## 1. Common normalized geometry

**Theorem 1.** Let \(a,b,N>0\), put \(M=ab\), and define
\[
F_{a,b}(x)=ax+\frac{bN}{x},\qquad x>0.
\]
With
\[
x_*=\sqrt{\frac{bN}{a}},\qquad t=\frac{x}{x_*},
\]
we have
\[
\frac{F_{a,b}(x)}{\sqrt{MN}}=t+\frac1t.
\]

**Proof.** Substitution gives \(ax=a x_*t=\sqrt{abN}\,t\) and \(bN/x=(bN/x_*)/t=\sqrt{abN}/t\). Adding the two equalities proves the claim. \(\square\)

Thus the normalized function is independent of the individual coefficients. Equality of normalized functions is not equality of their original coordinates.

## 2. Common discriminants versus integral representations

**Theorem 2.** For positive integers \(a,b,u,v\), define \(M=ab\), \(N=uv\), \(S=au+bv\), and \(D=au-bv\). Then
\[
S^2-D^2=4MN.
\]

**Proof.** Factor the left-hand side:
\[
(S+D)(S-D)=(2au)(2bv)=4abuv=4MN.
\]
\(\square\)

The identity establishes a common curve for pairs of coefficients with the same product. It does not imply that every coefficient pair represents every integral point on that curve.

**Example.** Take the known integers \(u=11\), \(v=13\), so \(N=143\), and let \(M=6\). The point \(S=59,\ |D|=7\) satisfies \(S^2-D^2=3432=4MN\). Its unordered summands are \(33\) and \(26\).

| Coefficient pair | Product | Integral representation of these summands |
| --- | ---: | --- |
| \(a=6,b=1\) | 6 | No |
| \(a=3,b=2\) | 6 | Yes: \(33=3\cdot11,\ 26=2\cdot13\) |

Neither 33 nor 26 is divisible by 6, whereas the second row is an explicit representation. This establishes the distinction without any numerical approximation.

## 3. Distance and admissibility

Let \(\Omega\) be a nonempty domain, \(z\in\Omega\) a distinguished point, and \(d\) a metric. The following labels describe different mathematical types of information, rather than claims about available algorithms.

| Label | Mathematical meaning |
| --- | --- |
| HILO | Direction relative to a reference point in an ordered domain |
| DIST | Certified lower bound on distance |
| UPPER | Certified upper bound on distance |
| REGION | Set certified to contain \(z\) |
| EMPTY | Certificate that a specified set does not contain \(z\) |
| COUNT | Cardinality of a specified admissible set, when finite |
| ATLAS | Union of certified excluded sets |
| RESIDUE | A modular restriction, on an integer domain |
| CURVE | A geometric relation |
| CERT | Justification for a stated restriction |
| EXACT | Exact value of a distance |

A lower distance bound and an upper distance bound are logically different statements. Neither a proposed bound nor a predicted region is a certificate without a justification.

## 4. Information intersection theorem

**Theorem 3.** Let \(A_1,\ldots,A_k\subseteq\Omega\), where \(k\geq1\), and suppose \(z\in A_i\) for every \(i\). Then
\[
z\in\bigcap_{i=1}^{k}A_i.
\]
If the intersection is the singleton \(\{w\}\), then \(z=w\).

**Proof.** Membership in each \(A_i\) is precisely the definition of membership in their intersection. If that intersection contains only \(w\), its member \(z\) must equal \(w\). \(\square\)

**Corollary.** If \(E_1,\ldots,E_k\subseteq\Omega\) are excluded sets, meaning \(z\notin E_i\) for each \(i\), then
\[
z\in\Omega\setminus\bigcup_{i=1}^kE_i.
\]

**Proof.** If \(z\) belonged to the union, it would belong to at least one excluded set, contrary to the hypothesis. \(\square\)

These statements require exact hypotheses. An empty intersection under the stated assumptions is impossible; it indicates that the domain or at least one asserted certificate is inconsistent.

## 5. Limits of the conclusions

Three distinct requirements must not be conflated:

1. **Correctness:** every asserted restriction contains the distinguished point.
2. **Completeness:** the intersection of those restrictions contains only that point.
3. **Efficiency:** establishing the restrictions and the resulting uniqueness has an independently justified computational cost.

Theorem 3 establishes the conditional implication from correctness and singleton completeness to identification. It does not establish completeness or efficiency for any particular computational problem.

The preceding results are complete elementary proofs of the stated mathematical claims. Prior experimental reports are motivation, not independently reproduced evidence in this note. No new cryptographic recovery method, performance advantage, challenge solution, or machine-checked Lean proof is claimed.
