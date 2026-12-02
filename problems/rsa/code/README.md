# Reproducing the calculations

[Faster Bounded Factor Recovery](reverse-route-speed/) ·
[Fixed experiments and receipts](../artifacts/reverse-route-speed/) ·
[21-theorem Lean project](../lean/projects/reverse-route-speed/).
Faster affine-row traversal and a separately evaluated classical Fermat
residue-wheel control use fixed synthetic inputs through 32 product bits.
Only `N` is supplied to each solver. Arithmetic identities and local
invariants are formalized; complete programs and timings have separate
computational evidence. No polynomial-time or cryptographic-scale factor
recovery is claimed.

[Euclidean Descent in Reverse Multiplication](../papers/reverse-route-blocks/) ·
[Reproduction code](reverse-route-blocks/) ·
[43-theorem Lean verifier](../lean/projects/reverse-route-blocks/verify.py) ·
[Data and receipts](../artifacts/reverse-route-blocks/).
Exact affine rectangle counting and direct selection of the least compatible
witness are evaluated through 4096-bit coordinate precision. All 4,042 fixed
small `N`-only controls recover their factors. No 4096-bit factorizer or
polynomial-cost global selector is claimed.

[Reverse-route scaling](reverse-route-scaling/) ·
[Paper and exact proof scope](../papers/reverse-route-scaling/) ·
[196-theorem Lean verifier](../lean/projects/reverse-route-scaling/verify.py) ·
[Integrated receipt](../artifacts/reverse-route-scaling/lean-verification.json).
Reproduce the bounded four-bit top-slot obstruction and exact 64-edge repair,
modular block lifts, explicit-table bounds, and supplied-operand Newton
measurements through 8192-bit precision. The degree law is proved end to end
in the accompanying Lean project. The arithmetic benchmark receives the odd
operand; an efficient factor selector from `N` alone remains open.

[Batched public evaluation, implicit geometric products, and ten generated 1024-bit trials](batched-evaluation/) · [Paper and complete proof companions](../papers/batched-evaluation/) · [Measured evidence](../artifacts/batched-evaluation/). The fixed-budget large-input experiment found no factors; bounded algebra timings are reported separately.

[Missing-sum extraction: bounded solve(N), multiplier search and public challenge attempts](missing-sum-extraction/) · [Results and complete proofs](../artifacts/missing-sum-extraction/)

[Actual bounded solve(x), resumable sum recovery and filtered multiplier searches](atlas-maps/#actual-bounded-factor-recovery) · [Challenge runner](atlas-maps/run_challenges.py) · [Completed target records](../artifacts/challenge-solver/)

[Index maps, character identities, residue fibers and a worked elliptic-curve factorization](index-map/) · [Paper](../papers/index-map/)

[Factor-sum residue filters](atlas-maps/residues.py) · [Complete seven-prime tables and cost records](../artifacts/sum-residues/)

[Semiprime atlas solver and the fixed −3 observation](atlas-maps/) · [Eisenstein arc searches and data](atlas-maps/eisenstein/)

[Hurwitz cutoff and evaluator checks](hurwitz-cutoff/)

[Replay the eight sawtooth and regulator experiments](sawtooth-regulator/)

[Factor-error Python, historical sources and replay commands](factor-error/README.md)

From the RSA directory run the following commands with Python 3. Disabling Python assertions skips mathematical checks.

~~~sh
python code/upper-words/upper_word.py
python code/upper-words/verify.py
python code/upper-words/multipliers.py
python code/nested-restoration/addition.py
python code/nested-restoration/counting.py
python code/prime-products/check_constructions.py
python code/carry-recurrence/verify.py
python code/interval-residues/checks/release.py
(cd code/carry-factor && python checks.py)
~~~

The upper-word checks and the nested enumerations use the standard library. The prime-products enumeration uses SymPy. The older carry and interval studies and the two optional upper-word fixture generators use python-flint 0.9.0. Fixture links point into [witness](../witness/). Each generator is separate from the decoder and uses known factors only when producing or scoring test data.

[Factoring exponents and benchmark reproduction](factoring-exponents/README.md)

## Prime-product rows and midpoint counts

Run `python3 code/tooth-midpoint/replay_evidence.py` from `problems/rsa` with assertions enabled. The [evidence register](../artifacts/tooth-midpoint/) lists each input, output and historical data source. The [code directory](tooth-midpoint/) includes the original square-form notebooks and classroom quadratic sieve.

The six first-center factors have individual ECPP primality certificates. With PARI/GP installed, run `python3 code/tooth-midpoint/check_primality.py` to verify the archived certificates.

The [Pascal prediction code](pascal-prediction/) replays the public RSA-280 scan, the 155-row sparse decoder and the finite four-by-four grid census with the Python standard library.

## Geometric aggregation

[Exact rectangular and box products](geometric-aggregation/), affine center audits, and quadratic-phase reduction checks. Explicit modulus and volume caps; measured rectangular algebra and separate theoretical multivariate bounds.
