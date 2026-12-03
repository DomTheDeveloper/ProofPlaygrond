# Making the efficiency questions mathematically complete

By **Dom the Developer**. December 2, 2026.

This contribution strengthens [`better.lean`](better.lean), the master agenda
for the existence of faster factoring algorithms in a fixed classical bit-machine
model. It proves relationships between its runtime targets, discharges the
unbounded-input assumption, and connects pointwise execution comparisons to
attained worst-case times. The constructions below also give exact machine traces on even inputs and an
input-only arithmetic algorithm on a residue class of balanced products.

## 1. Exact runtimes have attained finite maxima

[`Research/ExactWorstCase.lean`](Research/ExactWorstCase.lean) enumerates the
finite set of binary words of each length. For a machine that halts correctly on
every admitted input, the exact halting times therefore have a finite maximum.
The maximum is attained whenever the size class contains an admitted input; zero
precisely represents an empty size class.

`exactWorstTime` names that semantic maximum. The central equivalence is

\[
\operatorname{FactorsWithin}(M,T)
\quad\Longleftrightarrow\quad
\forall b,\; \operatorname{exactWorstTime}(M,b)\le T(b),
\]

given correctness of the same machine. Classical choice is used to name existing
execution times. No efficient evaluator for the maximum, or factoring algorithm,
is obtained by that choice.

An eventual strict improvement on **every** admitted input implies an eventual
strict improvement of the exact worst-case times: choose the input attaining the
candidate's maximum, compare the reference on that input, and bound it by the
reference's maximum. Uniform little-o improvement transports in the same way.
The reverse pointwise implication is not asserted.

## 2. The real L hierarchy is proved

For the literal envelope

\[
L(\alpha,c,N)=
\exp\!\left(c(\log N)^\alpha(\log\log N)^{1-\alpha}\right),
\]

[`Research/RealRateHierarchy.lean`](Research/RealRateHierarchy.lean) proves that
for any real exponents \(\alpha<\beta\) and positive \(c,d\),

\[
L(\alpha,c,N)\le L(\beta,d,N)
\]

for all sufficiently large natural \(N\). The complete log-log factor is included.
The proof uses the proved comparison of logarithmic powers with positive powers,
then transports the inequality to actual executions of the **same** machine.

Consequently the master targets satisfy

\[
\text{PolynomialFactoring}
\Longrightarrow \text{SmallerLExponent}
\Longrightarrow \text{EveryPositiveRealL13Constant}
\Longrightarrow \text{MainConjecture}.
\]

The machine is fixed before the universal quantifier over the positive constant.
The threshold may depend on that constant. None of these implications proves
the existence of the machine at its starting point.

## 3. Exponent zero is exactly polynomial time

[`Research/ZeroExponent.lean`](Research/ZeroExponent.lean) completes both
directions on each fixed machine:

\[
\bigl(\exists T,\;\operatorname{FactorsWithin}(M,T)
\land T\text{ is polynomial in }b\bigr)
\quad\Longleftrightarrow\quad
\exists c>0,\;\operatorname{FactorsWithinRealL}(M,0,c).
\]

For sufficiently large inputs, \(L(0,c,N)=(\log N)^c\). The forward implication
uses the logarithmic relationship between input length and numeric value. The
reverse implication rounds the real exponent and multiplicative constant up to
natural bounds and uses the exact worst-time function. Correctness at small
sizes is retained, including sizes outside the eventual polynomial threshold.

## 4. Both general discrete/real bridges are proved

[`Research/DiscreteToReal.lean`](Research/DiscreteToReal.lean) proves the
formerly assumed `DiscreteToRealBridge`. Write \(b\) for input length,
\(k=\operatorname{bitLength}(T(b))\), and
\(\ell=\operatorname{bitLength}(b)\). The discrete condition has the form

\[
k^3\le r b\ell^2,\qquad r<64/9.
\]

For every fixed \(s>1\), sufficiently large canonical inputs satisfy

\[
b\log 2\le s\log N,\qquad
\ell\log 2\le s\log\log N.
\]

Choose positive constants \(c_0<c\) inside the strict margin, with
\(r\le c_0^3\), \(c^3<64/9\), and \(s=c/c_0\). Then

\[
(k\log2)^3
\le c_0^3(b\log2)(\ell\log2)^2
\le c^3\log N(\log\log N)^2.
\]

The three binary-normalization factors cancel exactly. Bounding the logarithm
of each actual execution gives the real L13 bound for the same machine. The
strict margin absorbs rounding and finite thresholds; the theorem does not
claim an optimized finite crossover point.

[`Research/RealToDiscrete.lean`](Research/RealToDiscrete.lean) proves the
converse using the same machine and its exact worst-time envelope. Define

\[
D(b)=\sqrt[3]{b\,\operatorname{bitLength}(b)^2}\log2.
\]

The real exponent shape is eventually at most \(D(b)\). A real trace bound
\(t\le C L(1/3,c,N)\) therefore implies

\[
\operatorname{bitLength}(t)\log2
\le \log C+\log2+cD(b).
\]

A rational constant \(q>c\) can be chosen inside the strict cube margin.
The fixed charge \(\log C+\log2\) is eventually absorbed by
\((q-c)D(b)\). Cubing and cancelling \((\log2)^3\) yields the required
natural-number leading-cube bound.

The resulting master equivalences are

\[
\text{BetterDiscreteL13}\iff\text{MainConjecture},
\]

\[
\text{ZeroLeadingDiscreteL13}
\iff\text{EveryPositiveRealL13Constant}.
\]

The stronger reverse implication uses **one** exact worst-time function for all
positive rational references. Neither the machine nor that function depends on
which reference is selected. The two original bridge contracts are proved;
`charged_phases_suffice_for_main` no longer requires a supplied analytic bridge.

The reference cube \(64/9\) is the fixed conventional reference already used
by the project. These proofs do not certify which implementation is currently
fastest or establish a deterministic worst-case runtime for GNFS.

## 5. Unconditional output-size boundaries

[`Research/UnboundedInputs.lean`](Research/UnboundedInputs.lean) constructs a
canonical encoding of every positive natural and proves that the existing
distinct-semiprime promise contains arbitrarily long inputs. The infinitude
witness is \(N=2p\), with prime \(p>2\); no prime-density estimate is needed.

The model emits at most one bit on each of two output streams per transition.
Its existing pointwise lower bound is therefore

\[
b\le2\,\text{steps}.
\]

Combining this bound with the proved unbounded domain excludes **every**
\(o(b)\) runtime envelope. The previous exclusion of \(O(\log b)\) no longer
needs a supplied infinitude assumption. An exact deterministic speed comparison
also cannot declare a machine faster than itself.

If a correct linear-time reference exists, no candidate can have a uniform
little-o speedup over it in this explicit-output model. Constant-factor gains
are still possible. The result neither constructs a linear-time algorithm nor
proves a superlinear lower bound for factoring.

The global asymptotic exclusion is proved for the declared promise of all
distinct semiprimes. The pointwise output bound applies to individual odd and
balanced semiprimes as well; a separately restricted asymptotic promise would
need its own unbounded-domain lemma.

## 6. Cost-model boundary

The same finite-control machine must handle all inputs. Its transitions inspect
bounded stack-top information, change each stack by at most one bit, and emit
at most two output bits. Theorems bound actual traces; they do not attach an
arbitrarily favorable cost to an unrestricted mathematical function.

Dynamic preprocessing, setup, online work, and verification are charged when
performed in those traces. As in a fixed-program asymptotic model, program
description size and offline program synthesis are not charged. A concrete
claim about every input through a finite bit length must also account for
program size and construction, so an enormous precompiled table is not silently
presented as a practical speedup.

## 7. Verification and reproduction

The completed integration audit checks **2,176 public theorem declarations**
across **136 modules**, including **80 added declarations** relative to the
130-module baseline. The additions include supporting lemmas and interface
wrappers, rather than 80 independent mathematical discoveries.

All six new modules and four affected existing modules (`RSAMap.RealLTargets`,
`Research.PolynomialLBridge`, `better`, and `Master`) were freshly compiled.
The other **126** baseline modules were reused with source/object hash checks.
The axiom audit has exact returned-name coverage; its only reported axioms are
`propext`, `Classical.choice`, and `Quot.sound`. Source, object, compiler and
dependency-pin evidence was revalidated after the audit.

The project pins Lean **4.35.0** and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The integration check compiles the
new modules and `better`/`Master` with warnings as errors. It checks the current
public theorem names for forbidden axioms, scans source for proof holes and
kernel-check bypasses, and binds reused baseline sources and objects by hashes.
Baseline and external package caches are identified as reused rather than
reported as freshly rebuilt.

After installing the pinned toolchain, a normal source build is:

```sh
cd lean
lake exe cache get
lake build Master
```

The bounded integration verifier and its receipt are in
[`audit/better-foundations/`](audit/better-foundations/). Its help describes the
baseline cache inputs needed to repeat the exact bounded verification pass.

The public interface contains two intentional signature changes: the
`DiscreteToRealBridge` argument is removed from
`Better.charged_phases_suffice_for_main`, and the
`UnboundedSemiprimeInputLengths` argument is removed from
`Better.no_eventual_self_speedup`. Their conclusions are now proved without
those supplied assumptions. No existing goal definition was weakened.

## 8. Exact odd-input reduction and balanced residue search

One fixed parity dispatcher preserves each branch's transitions and output
streams. Its even branch emits the suffix of the input and the binary word for
2 in exactly `2b` transitions, where `b` is the input bit length. An odd
machine bounded by `T(b)` therefore extends to the full distinct-semiprime
promise with bound `max(T(b), 2b)`. The reduction preserves polynomial time,
linear time and every discrete rational leading-cube target.

For an odd integer `N ≥ 1024`, put `r = (floor(log₂ N) − 10) div 2` and
`M = 2^(r+1)`. Suppose the smaller factor is `p`, the larger factor is
`q ≤ 2p`, and `p ≡ 1 (mod M)`. Then `8M ≤ p < 32M`. The executable
`oneResidue N` tries `p = jM + 1` for `8 ≤ j < 32` and verifies the
quotient and product conditions. Both the scale and the candidate list come
from N. The theorem counts at most 24 candidate tests, including on a miss.
With ordinary binary long division, these fixed-many operations take
`O(b²)` bit operations and `O(b)` bits of working space. The Lean proof counts
candidate tests; the schoolbook bit-cost estimate is a separate algorithmic
argument.

The two 4,335-bit inputs below each have two 2,168-bit prime factors. Set
`P = 17·2^2163 + 1`, `Q = 1114877·2^2147 + 1`, and
`S = 1115985·2^2147 + 1`. For each integer `h = k·2^e + 1`, its odd
coefficient is smaller than `2^e`. Proth's theorem verifies primality from
`pow(a, (h-1)//2, h) == h-1`, with witnesses 3, 3 and 7, respectively.

| Input passed to the search | Candidate tests | Returned |
| --- | ---: | --- |
| `P·Q` | 10 | `(P,Q)` |
| `Q·S` | 24 | `none` |

The bare congruence and balanced interval test retains exactly `2^r` residue
pairs for every such odd N. The proof supplies mutually inverse maps between
the survivors and their indices, and proves `N < 4096·(2^r)²`. A program
that visits every survivor performs more than `√N/64` visits. One class can
be tested cheaply; covering all classes still requires a different argument.

[Parity completion](Research/OddReduction.lean) · [Frontier proof](Research/BalancedBoxFrontier.lean) · [Executable search and matched examples](Research/BoxCompletion.lean)

## Paths forward

The normalization and implication gaps addressed here are closed. The positive
algorithm-existence questions remain open in this project.

1. On the odd inputs, construct an N-only procedure that selects a short list of residue classes or tests a whole interval of classes at once. Prove coverage and charge the selection cost. Balanced inputs and inputs with widely separated factors both need coverage.
2. Construct an explicit uniform machine for one of the conjectured positive
   targets and prove its end-to-end bit cost, including preprocessing and output.
3. Connect any proposed N-only selector or compressed cover to that machine
   contract. Correctness of a representation alone supplies no efficient
   procedure for selecting the useful witness.
4. Treat finite-range experiments as measurements on their exact input family.
   Require independent inputs, a declared cost model, and complete first-answer
   accounting before drawing scaling conclusions.
5. Keep representation-specific barriers scoped to the representation. A global
   impossibility statement still needs coverage of every correct machine.
