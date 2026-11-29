# Sawtooth paths and binary carries

Read Sawtooth-paths-and-carries.pdf for the report and METHODS.md for definitions and proofs. The independent confirmation contains 10,000 generated 2,048-bit products, 2,000 from each of five source distributions. The archive includes the two complete numerical ground-truth paths for each new product, a small worked prime-row path table, and per-product forecasts. Define p as the smaller factor and q as the larger factor.

## Reproduce the numerical results

Use Python 3.10 or later, with no external dependencies for the numerical analyses. Run the commands from the extracted folder. The freeze step trains the two simple direction classifiers on the archived 5,000 older labels and writes the public relation predictions using only the 10,000 products. The evaluation step reads the new labels.

~~~sh
python3 study.py freeze
python3 study.py evaluate
python3 study.py census
python3 path_audit.py
~~~

To rebuild the PDF, install ReportLab and DejaVu Sans and run `python3 make_report.py`. The optional argument `--extract-original /path/to/blind_ratio_experiment.zip` to path_audit.py rebuilds the compact original score inputs and frozen band model. By default the script uses the included extracts. The per-product size forecasts use only the original fixed model, the group and N, and, after the first turn, the current parent. The whole-prefix metric counts products that stayed on the true path at every split.

To regenerate the 10,000 full synthetic examples independently, run the following in a fresh copy of the fresh directory with a C++17 compiler, OpenMP, and GMP. Generator outputs depend on the original GMP and C++ library implementations. The supplied data and Python-only scoring support reproduction without matching those dependencies.

~~~sh
cd fresh
mkdir -p private
g++ -O3 -std=c++17 -fopenmp generate.cpp -lgmpxx -lgmp -o generate
./generate
g++ -O3 -std=c++17 -fopenmp recheck.cpp -lgmpxx -lgmp -o recheck
./recheck
~~~

Sources A through E match the original study. A is a narrow/broader mixture, B is unrestricted, C has one wider band, D has one narrow band, and E has two separated bands. The generator selects a component, draws one odd probable prime from its band and another independently from the full 1,024-bit range, then rejects equal factors and products below 2^2047 while retaining that component. The generation uses deterministic seeded streams. All 20,000 factor occurrences passed a second GMP probable-prime check with 35 repetitions. Exact multiplication, ordering, bit lengths and product identifiers were verified. The 10,000 distinct product hashes are disjoint from the 29,000 prior product hashes in the included reference file. Compression timestamps can change on regeneration without changing decompressed contents.

## Data and outputs

| File | Meaning |
| --- | --- |
| plan.txt | Primary confirmation criteria fixed before evaluation |
| fresh/public_fresh.tsv | Group and public product, one row per case |
| fresh/private/labels.tsv | Synthetic ground truth including ordered factors and component |
| fresh/private/sources.tsv | Source parameters in units of 1/2048 |
| reference/labels.tsv | The separate 5,000 earlier examples used by the fitted direction controls |
| reference/original_band_models.json | Previously frozen band fits from 2,000 products per source |
| reference/original_score_inputs.tsv.gz | Compact original test rows with ratio truth and the two point predictions |
| results/frozen_public.tsv | Public base-5 exponents and eight binary forecasts per case, in the order recorded in freeze.json |
| results/freeze.json | Cryptographic digests of frozen model, forecast and input files |
| results/archived_ratio_audit.csv | Recomputed earlier 4,000-case MAE and 1% hit counts |
| results/size_turns.csv | Accuracy given each true larger parent, number of parents crossing an endpoint, full-prefix survival to turn 20 |
| results/binary_paths.csv.gz | The complete 1,023 numerical midpoint decisions for each generated factor, 0=left, 1=right |
| results/small_prime_paths.csv | Exact prime-row and integer-value paths for small products |
| results/relation.csv | Per-bit relative exponent forecast counts, subgroups and ordinary-bit controls |
| results/shifted.csv | Direct and majority votes, diagnostic with true smaller-factor cell, coverage of exact certificates |
| results/direction.csv | Phase-only and combined frozen direction models; squared-error columns are sums |
| results/direction_rows.csv.gz | Per-case supplied larger prefix, phase, two forecast probabilities and scoring labels |
| results/word_likelihood.csv | Model surprisal sums for the observed relative words |
| results/exact_census.csv | Complete finite exponent-pair enumerations for k=3 through k=10 |

Results for multiple depths on a product are dependent. Turn 512 and exponent position 509 were the preselected deep comparisons. Several subgroup cutoffs, extra depths and the replay of the frozen size model are descriptive analyses. No scoring validation used data from a deployed key or an external system. The small worked prime-rank paths use all five admissible rows in the indicated interval. The 1,024-bit data paths bisect numerical value. Prime-rank bisection uses a different midpoint rule.

The column ordinary_q_hits in relation.csv tests bit j+2. At j=1021 that is the known leading 1. The prespecified directional comparison uses j=509, where the ordinary bit is 511.

The histogram model for ordinary turn 512 uses the current larger prefix, N and the 64-bin phase arising from the shifted midpoint. The combined model additionally uses N mod 8 and a four-way bin of the public probability that the exponent XOR bit is one. Counts use pseudo-observations to shrink each phase rate toward 1/2 and each refined cell toward its parent phase rate. The training and test products are disjoint. Both models use a threshold of 1/2 for a right turn. A constant 1/2 probability has a Brier score of 0.25.

`SHA256SUMS` covers every delivered file other than itself. Use `sha256sum -c SHA256SUMS` in the archive folder to check the original delivery.
