# Claim register: Euclidean Descent in Reverse Multiplication

By **Dom the Developer** · December 2, 2026

This register separates the type of evidence from the scope of each claim.
The main publication is [paper.pdf](paper.pdf); the
[integrated Lean receipt](../../artifacts/reverse-route-blocks/lean-verification.json)
is the authoritative inventory of 43 new public declarations.

| Claim | Status | Evidence and limits |
|---|---|---|
| An affine rectangle count equals a difference of two floor sums | Lean checked | `AffineCount.lean`; equality to an actual filtered-list cardinality, signed coefficients, half-open bounds |
| Positivity means a compatible point exists; zero excludes every point | Lean checked | `rectangleCount_pos_iff`, `rectangleCount_zero_iff` |
| First-coordinate sums equal differences of weighted floor sums | Lean checked | `AffineMoments.lean`; actual coordinate sums |
| Count one makes the coordinate sum the unique coordinate | Lean checked | `rectangleCount_one_extract`; a supplied singleton rectangle is a hypothesis |
| Actual multiplication blocks are the stated affine modular graph | Lean checked | `partnerBlock_affine`, `doublingRectangleCount_floor_formula` |
| A suitable singleton with a narrow product window yields an exact product | Lean checked, conditional | `singleton_doubling_box_exact`; nonnegative factor lower bounds, corner inclusion, and product-window width below `M^2` are explicit assumptions |
| A full-grid corner product window narrower than `M^2` collapses to one point when `P0,Q0>=M` | Lean checked | `thin_grid_window_singleton`; concerns the full corner envelope only |
| The concrete rounded-quotient walk moves by exactly `M` when nonterminal | Lean checked | `ScanGeometry.lean`; `M>0`, `q>0`, `q^2<=N`; signed next values allowed |
| The concrete walk fixes `q` exactly at an ordinary product equality | Lean checked | `envelopeNext_fixed_iff` under its stated hypotheses |
| Euclidean floor-sum algorithm is correct | Written proof and audits | `COUNTING_PROOFS.md`; finite-sum specification is formal, operational recurrence is not yet formal |
| Reflection and wrap minima compute the least modular residue | Written proof and audits | `COUNTING_PROOFS.md`, `affine_minimum.py`; each modulus descent halves the modulus |
| The inverse graph yields the least horizontal rectangle witness directly | Written proof and audits | Complete gcd reduction includes nonunit/zero slopes and signed horizontal endpoints |
| Euclidean floor moments are correct | Written proof and audits | `MOMENT_PROOF.md`, `floor_moments.py`; separately reviewed recurrence |
| Canonical local count/direct selection has conservative `O(b^3)` bit work | Written cost proof | `M=2^b`; `O(b)` arithmetic rounds, `O(b)`-bit values, schoolbook charges; not linear time |
| The moment implementation uses at most `O(b^2)` stack bits | Written implementation analysis | Iterative stack of `O(b)` records of `O(b)` bits; library arithmetic workspace is additional |
| An exponential prime family defeats this quotient walk | Written proof plus bounded controls | Bertrand-based family in `GEOMETRY_NOTES.md`; applies to this walk only |
| Local arithmetic runs through 4096-bit coordinate precision | Bounded deterministic measurement | Count and direct-witness receipts; supplied affine descriptor and rectangle, not an `N`-only factorizer |
| The direct selector agrees with archived bisection on the identical cases | Bounded deterministic comparison | `witness-method-comparison.json`; later direct timings and earlier bisection timings are not synchronized |
| All 4042 equal-width small prime pairs are recovered from `N` alone | Complete bounded experiment | All distinct odd-prime pairs at factor widths 3 through 10; recovery capped below `2^20` |
| The small box program is faster than trial division | Not supported | At ten-bit factors, medians are 50.797 versus 3.416 microseconds; fewer final checks do not mean less total work |
| Building all low-prefix classes scales polynomially | False for this representation | Exactly `2^(ceil(n/2)-1)` possible odd low prefixes; `2^1023` at 2048-bit factor width |
| The lazy program must visit every prefix on some input | Not proved here | Capacity alone is not a first-answer lower bound |
| A polynomial total region/box bound follows from the local polynomial primitive | Not established | The count of regions constructed and visited remains uncontrolled |
| A 4096-bit product can now be factored by this method | Not established or tested | 4096 refers to local coordinate precision in the large experiment |
| The direct selector is a current-word-only factor decoder | Not established | Arithmetic workspace and a supplied prefix are used; route-state and software memory are distinct |
| No efficient graph construction can exist | Not proved | The obstructions concern specified walks and certificates, not arbitrary implicit graphs |
| Euclidean floor sums or modular minima are newly invented here | No priority claim | Existing Euclidean arithmetic methods are credited; the publication records the derivation, application, proofs, and evidence |

## Bit-length conventions

- `b` in the local benchmarks means `M=2^b`: coordinates have `b` bits.
- `n` in the toy audit is the common bit length of each factor.
- A 4096-bit product with two 2048-bit factors has `n=2048`.
- The toy program's doubling layout then uses `M=2^1024`; it has `2^1023`
  possible odd prefixes. Its scope is not all possible factor-size splits.
- An integer with product bit length 4096 need not have two 2048-bit factors.

## Evidence provenance

The counting/minimum sources and receipts are preserved byte for byte.
The moment and toy verifier ports preserve the numerical algorithms and
non-timing results; their directories retain original receipts, original
verifier text, and explicit port-provenance files. The final integrated Lean
receipt records repository-relative source paths and exact hashes. Earlier
component receipts are retained as historical evidence and are explained in
the [formal evidence README](../../artifacts/reverse-route-blocks/formal/README.md).

## Paths forward

Close the operational Lean proof gap for the Euclidean implementations,
then seek a complete prefix/region representation with a polynomial bound
on construction, queries, transitions, stopping, and decoding. Large local
integer sizes and short local descents are already supported; a complete
global selection bound is the missing theorem.
