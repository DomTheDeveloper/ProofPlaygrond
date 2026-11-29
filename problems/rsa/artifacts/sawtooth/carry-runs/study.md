# Carry runs in prime factor exponents

Start with Carry-run-results.pdf for the findings. PROOFS.md gives the exact run law, fixed and selected-block probabilities, the Fibonacci one-guess bound, and the identification with Stern’s diatomic sequence. The new input contains 5,000 full-width 2,048-bit synthetic products. The previous cohort contains 10,000 separate synthetic products from the same five sources. All outcomes measure relationships between bits in the signed base-5 exponent coordinates unless a column explicitly names an individual factor or individual exponent.

## Reproduce

Python 3.10 or later is sufficient for every numerical analysis. From the extracted folder run

~~~sh
python3 verify_identities.py
python3 verify_sets.py
python3 experiment.py freeze
python3 experiment.py score
python3 public_sets.py freeze
python3 public_sets.py score
~~~

To regenerate the PDF, run `python3 make_report.py` with ReportLab and DejaVu fonts installed. The report appears under output/pdf. The generator and supplemental primality check require a C++17 compiler, OpenMP and GMP. To regenerate in a separate copy of the fresh folder, preserving the supplied data, run

~~~sh
mkdir -p private
g++ -std=c++17 -O3 -fopenmp generate.cpp -lgmpxx -lgmp -o generate
./generate
g++ -std=c++17 -O3 -fopenmp recheck.cpp -lgmpxx -lgmp -o recheck
./recheck
~~~

## Files and inputs

| Path | Contents |
| --- | --- |
| plan.txt | Fixed tests, ties, locations and the confidence rule |
| carry_blocks.py | Modal relation words, exact probabilities, and selected contiguous blocks |
| unit_coordinate.py | Signed base-5 exponent modulo 2^k |
| experiment.py | Public-only forecasts and the later scoring pass |
| public_sets.py | Extra analysis combining multiple public runs, exact probabilities and whole-word sizes |
| verify_identities.py | Exhaustive independent checks of all conditional blocks through 10 exponent bits |
| verify_sets.py | All masks through 6 bits, optimality tests for 3 budgets and exact Stern identification through 10 bits |
| fresh/public_fresh.tsv | Group and public product for the new confirmation |
| fresh/private/labels.tsv | The ordered labeled probable primes, source component and designated factor |
| fresh/private/sources.tsv | Generating bands on a scale of 1/2048, with mixture weights |
| inputs/archived_public.tsv and inputs/archived_labels.tsv | Reproduction inputs from the preceding 10,000-product study |
| inputs/old_product_ids.txt.gz | 39,000 earlier unique product hashes for the nonoverlap check |
| results/*_frozen.tsv.gz | Row-level, product-only contiguous-block predictions and exact probability numerators |
| results/*_scores.tsv.gz | Revealed block outcomes and individual controls for each frozen prediction |
| results/scores.csv and selected_lengths.csv | Main counts, stratification and length distributions |
| results/*_sets_public.tsv.gz | Extra selected positions as a bit mask, exact mass, lower bound, number of possible whole relation words and modal cost |
| results/sets_summary.csv and set_lengths.csv | Extra multiple-run results and sample-wide summaries |
| results/*_run_checks.json | Counts and lengths of all constant public runs, with deterministic violations checked |
| results/*_first_example.json | First public-order example for each cohort |
| results/exact_census.csv and extra_exact_checks.txt | Exhaustive finite-state validation |
| results/freeze.json and sets_freeze.json | Input or forecast file digests |
| results/primality.txt | Independent supplemental probable-prime checking |

The original plan tests exponent bits 128 through 509, counting from the least significant. Predictions depend only on N. The source group is copied onto records for stratification and never enters a forecast. For fixed windows the upper endpoint is always bit 509. The “selected4” and “selected8” tests choose the most likely pattern and position of a contiguous block of that length. The “longest95” test chooses the longest contiguous block of all opposite bits with at least 95% model confidence. Ties within that test use confidence then lowest start. Confidence numerators in the row files have denominator 2^510. A 1 in a relation mask means differing exponent bits. Binary example strings label the higher-order bit first. The report’s worked position-by-position illustration explicitly labels its increasing bit order.

Synthetic primes are rejection samples by size band. The generator fixes the mixture component while rejecting pairs that would give a shorter product. The five groups have 1,000 new cases each. They are the unrestricted source, single narrow band, single wider band, separated-band mixture and overlapping-band mixture from the earlier studies. New random streams used a new seed and row namespace. Every multiplication, factor ordering and input width was verified. Each of the 10,000 new factor occurrences passed a second 35-repetition GMP probable-prime test. The 5,000 product hashes are unique and disjoint from the prior 39,000. Frozen forecasts are joined to labels by a SHA-256 digest of the decimal N. The independent confirmation is the primary sample. The older 10,000-product archive provides a separate replication. Extra multiple-run selection is exploratory.

Confidence and exact averaging theorems refer to independent uniform exponent residues. Source-specific realized frequencies refer to this generated sample. Wilson intervals use one binary outcome per product. Several tasks on the same product are dependent. The results include no recovery experiment for unknown integer factors.

The companion SHA256SUMS file covers the original delivered byte streams. Re-running the code can change gzip container timestamps without changing decompressed content.
