# End-to-end ANF degree classification

By Dom the Developer. December 2, 2026.

## Result

The original odd modular partner map now has a fully linked Lean proof of its exact vectorial Boolean algebraic degree. For every odd integer N and every width k >= 3, let F(N,k) send an odd residue p to the unique odd residue q = N times p inverse modulo 2^k. Its degree is:

- max(1,k-3) when N modulo 8 is 1 or 7;
- max(1,k-4) when N modulo 16 is 5 or 11;
- max(1,k-5) when N modulo 16 is 3 or 13.

The theorem is `ReverseRoutes.DegreeBridge.oddPartner_degree_all_width` in `OddPartnerDegree.lean`. Its hypotheses are only that N is odd and k >= 3. The modular function, Boolean encoding, ANF transform, degree, and all bridges are concrete definitions with proved links. No recurrence, degree bound, normalization identity, base case, or pairing-parity condition is left as a hypothesis of the final theorem.

The explicit corollary `oddPartner_degree_8192` is also kernel checked. It gives 8189, 8188, or 8187 in the same three classes. It instantiates the universal proof; it does not compute an 8191-variable truth table.

## Actual function and bit conventions

`oddPartnerNat` is defined independently of the principal-map classification by the geometric inverse formula from the earlier verified arithmetic module:

    (N * geometric(-2 * floor(p/2), k)) modulo 2^k.

Here p is the natural number produced by `oddEncode`. For m = k-2, `oddEncode m (v,s) = 1 + 2*s + 4*encode m v`. The last Boolean cube coordinate s is bit one of p; the m earlier cube coordinates are bits two through k-1, in their ordinary order. This is a fixed ordering of the k-1 free input bits. The output uses the same ordering. Bit zero is the fixed constant one.

`oddPartnerNat_iff` proves the exact modular multiplication characterization and uniqueness. `oddPartner_value` proves that decoding and re-encoding its output returns that actual residue. `oddPartner_product` proves p*q congruent to N modulo 2^k. These statements prevent the degree theorem from referring silently to a substitute coefficient family or an informal equivalent formula.

`vectorRank` is the maximum rank of the actual coordinate ANFs. `rank` is zero for the zero polynomial and one plus the highest squarefree monomial degree otherwise. `vectorDegree` subtracts one, assigning degree zero to constant maps. The maps in the classification are nonconstant, so their rank is at least two.

## Proof components

### Actual bits and initial cases

`PrincipalBits.lean` connects the concrete integer modular partner from the frozen `PrincipalPartner.lean` to the actual Boolean cube and ANF transform from `DegreeStructure.lean`. It proves half- and quarter-modulus translations, the next-coordinate recurrence, cube encoding and decoding, involution, absence of fixed points for odd integer parameter a, and invariance of the remainder.

The recurrence is for the ANF of the actual extracted bit. The initial cases are reduced to finitely many residue classes of the unrestricted integer parameter and checked by Lean's kernel reduction (`decide`). Negative parameters are included.

### Pairing and principal-map degree

`FiniteParity.lean` proves that a Boolean function invariant under a fixed-point-free involution of the actual finite Boolean cube has even truth-table parity. A complete, duplicate-free cube enumeration and paired-list induction justify the parity step. The highest ANF coefficient equals that actual parity.

`PrincipalDegree.lean` joins those results to the already verified coefficient induction. For every integer a and every m >= 1, the concrete principal map

    G(a,m)(x) = (a-x)/(1+4*x) modulo 2^m

has degrees max(1,m-1), max(1,m-2), and max(1,m-3), respectively when a is even, a is 1 modulo 4, or a is 3 modulo 4. The three main declarations are `actual_even_vectorDegree`, `actual_one_mod_four_vectorDegree`, and `actual_three_mod_four_vectorDegree`.

### Arithmetic normalization

`AffineCoordinates.lean` defines the explicit sign shear

    shear(v,s) = (v XOR s in every coordinate, s)

and proves that applying it twice returns the original word. `AffineNormalization.lean` proves the exact arithmetic conjugacy of the original odd partner with the principal map plus its sign coordinate. For odd N, define c to be true exactly when N is 3 modulo 4, and define

    a = (signedValue(c,N)-1)/4,
    signedValue(c,N) = -N if c is true, and N otherwise.

The signed integer is used before division; it is not first reduced modulo a small power of two. This handles the previous small-width representative issue. The three mappings from the residue class of N to the class of a are proved. The conjugacy theorem `oddPartner_normalized` follows from the actual modular multiplication equation and uniqueness.

### ANF invariance and the final join

`AffineDegree.lean` proves the exact transformation of the actual ANF under coordinate complement and under the shear. Translation preserves rank, while the translation difference lowers rank by at least one. The shear coefficient identity then proves `rank_anf_shear` with no assumed degree bounds.

`AffineVector.lean` lifts the scalar theorem to vectorial degree. It proves preservation under both input and output shear and proves that adjoining an independent XOR sign coordinate changes degree d to max(1,d).

`OddPartnerDegree.lean` applies these proved identities to the independently defined original partner function. It proves all three classes, joins them into the all-width theorem, and instantiates the result at width 8192. There is no remaining semantic or normalization gap in this ANF classification.

## Verification and frozen inventory

`verify_degree.py` rebuilt five reused arithmetic/ANF modules and all eight new modules from source in a clean build directory using Lean 4.35.0. It scanned the sources for forbidden proof shortcuts and printed the axioms of every new public theorem. All 128 new theorem declarations are public, all 128 were audited, and all modules compiled without warnings. The only reported axioms were Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

The eight modules, in dependency order, are:

| Module | Public theorems |
|---|---:|
| PrincipalBits | 30 |
| FiniteParity | 10 |
| PrincipalDegree | 17 |
| AffineCoordinates | 2 |
| AffineDegree | 25 |
| AffineNormalization | 28 |
| AffineVector | 10 |
| OddPartnerDegree | 6 |
| Total | 128 |

`degree-verification.json` records every source hash, compiler version, counts, build timings, and audit metadata. `AuditDegree.lean` contains the explicit audit commands; `verification-logs/AuditDegree.log` contains all 128 audit results.

## Computational scope

The theorem concerns the partner returned when one odd operand p is supplied. It does not select a factor p from N alone. Modular compatibility also does not by itself impose the exact integer equation p*q=N with desired factor sizes. The theorem does not prove a fast factor selector, a polynomial-time factoring algorithm, or a lower bound for every possible arithmetic circuit. High Boolean degree is compatible with efficient modular arithmetic.

The formal ANF transform specifies mathematical degree. It is not proposed as an evaluation algorithm for 8192-bit inputs. Runtime scaling of a single modular partner evaluation and the problem of selecting a true factor must therefore be reported separately from this completed degree classification.
