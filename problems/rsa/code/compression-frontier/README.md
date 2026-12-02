# Compression model: executable integer constructions

By **Dom the Developer**.

Two constructions, using Python's standard library and integer arithmetic:

* `construct(N, theta)` returns the exact minimum common budget for rational
  theta, plus a power-only feasibility/minimality certificate.
* `construct_sum(N)` returns the rounded sharp sum family for theta=1/2.
  It guarantees a total term ceiling at most 9*ceil((N/144)^(1/6)); it does
  not claim to minimize the integer sum for every input.

These programs construct parameters for a declared cost model. They do not
compute factors. The original application proposition still requires a
complete compressed evaluation family and a full runtime accounting.

## Run

From the repository root:

```bash
python3 problems/rsa/code/compression-frontier/compression_schedule.py 65
python3 problems/rsa/code/compression-frontier/compression_schedule.py 33 --theta 2/3
python3 problems/rsa/code/compression-frontier/compression_schedule.py 144 --objective sum
python3 problems/rsa/code/compression-frontier/test_compression_schedule.py --output results/compression-frontier
```

The first case returns t=3,r=9,B=3. The second returns t=3,r=5,B=3,
with predecessor capacity 32<33. The sum case returns k=1,r=9,B=2,
with term ceilings (2,3,2,2) and total 9.

Run tests without Python's `-O` flag: test assertions intentionally fail on
disagreement. Invalid types and nonpositive inputs are rejected. Rational
exponents must be `Fraction` objects or strings, avoiding accidental large
binary-float fractions.

## Proof and evidence

The formal development is in `lean/Research/Compression*.lean`. Read
[the construction report](../../../../lean/INTEGER_COMPRESSION_CONSTRUCTION.md)
for exact statements, assumptions, proof scope and Lean commands.

Published test records are in
[the artifact directory](../../artifacts/compression-frontier/).
The root-search implementation is independently tested; the certificate's
mathematical implication is proved by Lean's `power_certificate_optimal`.
No Lean verification claim is made about the Python interpreter or source.
