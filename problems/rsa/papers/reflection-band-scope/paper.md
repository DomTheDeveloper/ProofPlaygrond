# The scope of offset-reflection cancellation: a centered-band generalization, and why the curved cavity escapes it

**Research continuation of DomTheDeveloper/math — building on
[`papers/paired-cancellation`](../paired-cancellation/paper.md) (Sections A, C, D, E)
and [`papers/floor-sum-barrier`](../floor-sum-barrier/paper.md).**
All results are restricted theorems. No new factoring exponent, no factorization
of any RSA challenge, and no general incomplete-character-sum evaluator is claimed.
Every statement below is checked exactly by [`verify.py`](verify.py)
(`python3 verify.py`, exit 0 iff all pass).

## 0. Summary

The paired-cancellation *wide-band reflection theorem* evaluates, in `O(k)`
arithmetic operations, the full-period count of paired floor crossings
`C = Σ_x ⌊(P(x)+E)/D⌋ − ⌊P(x)/D⌋` for a quadratic `P`, modulus `D=l^k`
(`l≡3 mod 4`), and a **constant** offset `E` whose band `[1,E]` satisfies the
centering condition `E+1 ≡ 2j0 (mod D)`. This note does two things.

1. **Generalize it (next level).** We give the exact mechanism as a one-line
   identity — `C = (skeleton) + (incomplete quadratic character sum of a linear
   argument)` — and show the reflection kills the character sum for **any band
   symmetric about the tangency `j0`**, not only `[1,E]`. This extends the usable
   family from `wide.c`'s single interval to every centered annulus `[j0−r,j0+r]`,
   and exhibits the exact `O(k)` formula (Theorem 1). We also pin the mechanism to
   `l≡3 mod 4` (Prop. 2): for `l≡1 mod 4` the same reflection *doubles* the
   character sum instead of cancelling it.

2. **Find the counterproof.** The leftover character sum of a **non-centered**
   band is, already at `k=1`, exactly an imaginary-quadratic class number
   (Theorem 3) — the `floor-sum-barrier` object. For the RSA-280 Taylor cavity,
   whose offset `E(u)=N u^{d+1}` is variable and curved, we prove the reflection
   mechanism **cannot** apply: neither the offset reflection (it requires a
   symmetric width profile, i.e. a constant offset) nor the affine reflection of
   paired-cancellation §E (ruled out because `D=L^{d+2} > (d+1)!`) cancels the
   character part (Theorem 4). The residue is therefore genuinely class-number /
   `L`-value-grade, not a missing trick. This confirms, *for this mechanism class*,
   the obstruction that paired-cancellation §E and floor-sum-barrier §5 left open.

## 1. Setup and the exact root-count split

Let `D=l^k`, `l` an odd prime, `P(x)=a x²+b x+c ∈ ℤ[x]` with `gcd(a,l)=1`. Put
`A=4a`, `B=b²−4ac`, and for an integer offset index `j`, `δ_j = B − A j`
(`= b²−4a(c+j)`, the discriminant of `P(x)+j`). Completing the square
`z=2ax+b` (a bijection mod `D` since `gcd(2a,l)=1`) gives, over a full period
`x∈[0,D)`,

> `#{x : P(x) ≡ −j (mod D)} = N(δ_j)`, where `N(w)=#{z mod D : z²≡w (mod D)}`.

**Lemma (root count).** For `w` with `l`-valuation `v=v_l(w)`:
`N(w)=0` if `v<k` is odd; `N(w)=l^{v/2}·(1+(u/l))` if `v=2t<k` with unit
`u=w/l^v`; and `N(w)=l^{⌊k/2⌋}` if `v≥k`. (Hensel lift of the two simple roots of
a quadratic residue; `(·/l)` the Legendre symbol.) Split `N(w)=m(w)+χ̃(w)` into the
**skeleton** `m(w)` (the `l^{v/2}` or `l^{⌊k/2⌋}` factor, character-free) and the
**character part** `χ̃(w)=l^{v/2}(u/l)` for even `v<k`, else `0`.

By Section A of paired-cancellation, for a **constant** offset `E` the full-period
count is `C = Σ_{j=1}^{E} N(δ_j)`. Hence, for any offset band `J⊆[1,D−1]`,

> **`C(J) = Σ_{j∈J} N(δ_j) = M(J) + X(J)`,  `M(J)=Σ_{j∈J}m(δ_j)`,  `X(J)=Σ_{j∈J}χ̃(δ_j)`.**  (★)

`X(J)` is an **incomplete quadratic character sum of the linear argument** `δ_j=B−Aj`.
`verify.py` (`reframing`) confirms `C(brute)=M+X` and that `X=0` on the centered
band `[1,E]`.

## 2. The reflection, and the generalized centered-band theorem

`δ_j` is affine in `j` with its zero at `j0 = B/A (mod D)`. The involution
`ρ: j ↦ 2j0 − j (mod D)` therefore negates the discriminant exactly:

> `δ_{ρ(j)} = B − A(2j0−j) = B − 2B + A j = −(B−A j) = −δ_j (mod D).`

Because `l≡3 mod 4` gives `(−1/l)=−1`, we have `χ̃(−w) = −χ̃(w)` for every `w`
(same valuation, unit part negated, character flipped). So `ρ` pairs each term of
`X` with its negative. Its only fixed point is `j≡j0`, where `δ=0` and `χ̃=0`.
Hence:

> **Theorem 1 (centered-band cancellation; generalizes §C/§D).**
> If the band `J⊆[1,D−1]` is `ρ`-symmetric (`j∈J ⟺ 2j0−j∈J`) — in particular any
> centered annulus `J=[j0−r, j0+r]` — then `X(J)=0` and
> `C(J)=M(J)=Σ_{0≤2t<k} l^{t}(V_{2t}−V_{2t+1}) + l^{⌊k/2⌋} V_k`,
> where `V_s = #{j∈J : j ≡ j0 (mod l^s)}`. This is `O(k)` floor divisions.
> The degree-`m` monomial family of §D (`gcd(m,l−1)=2`, `l∤m`) is the same
> statement with weights `l^{(m−1)t}`.

`wide.c` is the special case `J=[1,E]`, `E+1=2j0`. Theorem 1 removes the
"must start at 1" restriction: the count over any middle band `[j0−r,j0+r]` — which
`wide.c` explicitly does not handle — is now `O(k)`-exact. `verify.py` (`T1`) checks
the formula against brute force for radii `r=1,2,4,7` across five
`(l,k,a,b,c)`.

> **Proposition 2 (special to `l≡3 mod 4`).** For `l≡1 mod 4`, `(−1/l)=+1`, so
> `χ̃(−w)=+χ̃(w)` and `ρ` maps `X` to `+X`: a centered band gives `X(J)=2·(half) `,
> not `0`. No scalar involution negates the quadratic character (only `δ↦±δ` are
> scalar involutions and `(−1/l)=+1`), so there is no centered-band cancellation.
> `verify.py` (`P2`): centered-band character sums `0, 2, 4` for `l=5,13,17`.

## 3. The leftover is a class number

A **non-centered** band is not `ρ`-symmetric, so `X(J)≠0` in general and must be
evaluated. At `k=1` the canonical half-band is the classical incomplete sum:

> **Theorem 3 (class-number identity).** For a prime `l≡3 mod 4`, `l>3`,
> `Σ_{n=1}^{(l−1)/2} (n/l) = (2 − (2/l))·h(−l)`,
> where `h(−l)` is the class number of `ℚ(√−l)`.

This is Dirichlet's class-number formula specialized to the half-interval; by (★)
it is exactly the character part `X` of a half-period non-centered band. So the
quantity the reflection *cannot* remove is, already at `k=1`, an imaginary-quadratic
class number — the same object `floor-sum-barrier §3` identifies as the barrier for
the degree-2 curved count. `verify.py` (`T3`) confirms the identity for
`l=7,…,71` with `h(−l)` computed by counting reduced forms.

## 4. Counterproof: the curved cavity offset escapes both reflections

For the RSA-280 lower-half Taylor cavity (paired-cancellation §E) the offset is
`E(u)=N u^{d+1}` (degree `d+1≥2` in the source coordinate `u`), modulus
`D=L^{d+2}`. For a **variable** offset, Section A gives
`C = Σ_{j≥1} #{u : P(u)≡−j (mod D), E(u)≥j}`. There are two candidate reflections,
and both fail.

**(a) Offset reflection (`j`-space).** The only scalar involution that flips the
character is `ρ`. Applied to the variable-offset sum, `ρ` cancels `X` **iff** the
offset multiplicity `w(j):=#{u : E(u)≥j}` is symmetric under `j↦E_max+1−j`. For a
monotone offset `w` is strictly monotone, so the symmetry fails. Concretely for a
constant offset the profile is flat (`[7,7,7,7]`), while the curved offset gives a
strictly decreasing profile (`[6,6,5,5,…]`); and under a genuinely `u`-dependent
offset the character part — always `0` for a constant centered band — becomes
nonzero. `verify.py` (`T4` width/char).

**(b) Affine reflection (`u`-space), = paired-cancellation §E.** The alternative is
a global `Q(u)=P(su+t) (mod D)` with `gcd(s,D)=1`. Taking `d+1` forward differences
of `Q−P` (degree `d+1`, leading coefficient `±N s^{d+1}`) forces
`D ∣ (d+1)!·N·s^{d+1}`; as `gcd(Ns,D)=1`, this needs `D ∣ (d+1)!`, impossible
since `D=L^{d+2} > (d+1)!`. `verify.py` (`T4` affine) confirms
`log₂D > log₂(d+1)!` at `d=2,6` and at the RSA-280 degree `d=928`
(`431520 > 7825`).

> **Theorem 4 (obstruction / counterproof).** For the curved cavity offset
> `E(u)=N u^{d+1}` (`d≥1`) with `D=L^{d+2}`, neither the offset reflection `ρ`
> (which requires a constant offset) nor the affine reflection (ruled out by
> `D∤(d+1)!`) cancels the character part of the full-period count. Hence the
> paired-floor count retains an incomplete quadratic character sum of the form (★),
> which by Theorem 3 is class-number / `L`-value-grade.

**Corollary.** The paired-floor reflection is an exact `O(k)` evaluator *precisely*
on tangency-centered bands with constant offset. It does not extend to the RSA-280
Taylor cavity. The obstruction the program keeps meeting is therefore structural —
the incomplete character sum is a class number, not a missing cancellation — exactly
the wall `floor-sum-barrier §5` names and `unified-search` lever 1 forbids crossing
cheaply.

## 5. Honest scope

Theorem 1 and Proposition 2 enlarge and delimit a known restricted theorem;
Theorem 3 is classical (Dirichlet); Theorem 4 sharpens paired-cancellation §E with
a second, independent obstruction and ties the residue to the class-number barrier.
Nothing here improves a factoring exponent, evaluates a general incomplete character
sum, or factors any RSA modulus. Centering, Hensel lifting, cyclic unit groups and
the Dirichlet class-number formula are classical; the contribution is the exact
`skeleton + character` reframing (★), the centered-band generalization, the
`l≡3 mod 4` dichotomy, and the two-pronged curved-offset impossibility for the
reflection mechanism.

## Reproduction

`python3 verify.py` — exact integer arithmetic, no dependencies; prints each check
and exits `0` iff all pass (reframing, T1 generalized band, P2 `l≡1` non-cancellation,
T3 class-number identity, T4 affine + width + character obstructions).
