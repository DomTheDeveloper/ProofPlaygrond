# Geometric aggregation: recorded evidence

By **Dom the Developer**, December 2, 2026.

The rectangular benchmark records a fixed 40-bit modulus and ten public algebra
shapes. All three methods return the same scalar on every case. These are scalar
products with known public test parameters, not recovered prime factors.

| Shape | Rectangle ms | Independent rows ms | Streaming ms | Rows / rectangle |
| --- | ---: | ---: | ---: | ---: |
| 1 × 1,048,576 | 8.986058 | 9.036945 | 257.841046 | 1.006× |
| 2 × 524,288 | 9.094262 | 12.636743 | 244.748460 | 1.390× |
| 16 × 65,536 | 9.125959 | 25.620228 | 249.896362 | 2.807× |
| 64 × 16,384 | 8.781630 | 48.737522 | 235.797715 | 5.550× |
| 256 × 4,096 | 9.311709 | 99.645001 | 245.165419 | 10.701× |
| 512 × 2,048 | 8.976854 | 136.082313 | 265.889710 | 15.159× |
| 700 × 1,497 | 10.795166 | 168.428171 | 226.671395 | 15.602× |
| 513 × 2,044 | 8.957704 | 135.759936 | 229.622130 | 15.156× |
| 37 × 28,339 | 9.449656 | 42.095873 | 233.853679 | 4.455× |
| 1,024 × 1,024 | 8.511633 | 163.084209 | 226.296099 | 19.160× |

Each time is the median of three complete fresh calls. The raw nanosecond samples,
paired ratios, returned residues, arithmetic counters and source hashes are in
`rectangular_benchmark_results.json`. The independent-row control repeats setup
for each row; no comparison with an optimized globally shared control is claimed.

The remaining receipts check algebra and exact geometry. The quadratic-phase
receipt verifies reductions using direct evaluation, not the complexity of the
imported fast multivariate algorithm. Correctness checks supplement the complete
proofs and do not establish universal statements by themselves.

[Complete paper](../../papers/geometric-aggregation/paper.pdf) ·
[LaTeX](../../papers/geometric-aggregation/paper.tex) ·
[Source code](../../code/geometric-aggregation/)
