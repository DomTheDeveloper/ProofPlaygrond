# How many factor-exponent bits can a product predict jointly?

Read Carry-checkpoint-results.pdf for the findings and PROOFS.md for definitions, the optimization proof, the square-root law and the individual-factor symmetry. All primary forecasts use only a public product N. The target at each selected position is whether the two factor exponents have the same or different binary digits.

## Reproduce the study

The numerical analyses use Python 3.10 or later and the standard library. From the extracted directory run

~~~sh
python3 verify.py
python3 experiment.py freeze
python3 experiment.py score
python3 structure.py
python3 precision.py
python3 scaling.py
~~~

The scale experiment uses four worker processes for its larger independent inputs. Rendering the optional PDF also requires ReportLab, Matplotlib and the DejaVu fonts. Run `python3 make_report.py` to rebuild it in output/pdf.

## Inputs

The new 5,000 rows contain 1,000 full-width 2,048-bit products from each of five sources. One factor is sampled in the chosen band, the other independently in the unrestricted 1,024-bit range. Both labels are GMP probable primes. The generator rejects equal factors and short products, retaining the originally selected mixture component. Separate deterministic streams and a new seed distinguish the cohort from earlier runs. All new IDs were checked against 44,000 distinct earlier decimal-product SHA-256 hashes. Every new factorization was verified by multiplication. A further 35-repetition GMP probable-prime test passed for all 10,000 new factor occurrences.

The replication contains the preceding study's separate 5,000 cases. It is deliberately scored on exactly the same public rules. Source labels appear only in the split tables. Group A is the narrow/broader mixture, B is unrestricted, C is one wider band, D is one narrow band, and E has two separated bands. The exact source parameters accompany the data.

To regenerate the new data in a separate copy of the fresh folder, use a C++17 compiler, OpenMP and GMP.

~~~sh
mkdir -p private
g++ -O3 -std=c++17 -fopenmp generate.cpp -lgmpxx -lgmp -o generate
./generate
g++ -O3 -std=c++17 -fopenmp recheck.cpp -lgmpxx -lgmp -o recheck
./recheck
~~~

## Forecasts and comparisons

A one in the predicted relation means the exponent digits differ. All eligible positions are between 128 and 509, counted from the least significant digit. All masses in the frozen files are integers with common denominator 2^510. The mask says which positions were selected. A bit set in ones specifies a predicted difference there. A zero inside the mask specifies a predicted equality. Empty masks are abstentions. Reported mean cardinalities include abstentions; accuracy is computed only over issued forecasts.

| Method | Meaning |
| --- | --- |
| opt90, opt95, opt99 | Maximum number of arbitrary selected positions and arbitrary bits at the stated joint confidence |
| previous95 | Preceding study's all-difference suffixes, chosen with a union-bound budget |
| extended95 | Exactly the same success event, with all forced next positions included |
| opposite95 | True optimum when every selected relation must be a difference |
| contiguous95 | True optimum for one contiguous block, including its terminal equality when applicable |

The primary objective was set in plan.txt. Among maximum-cardinality choices the exact solver takes the most probable, then the earliest ending position, then the earliest predecessor recursively. Probabilities refer to independent uniform exponent words conditional on their sum. Empirical success rates use exact labels of the two generated prime cohorts. The fitted-band size model plays no role. At the benchmark threshold, the earlier 5,000-product all-difference count reproduces the preceding study's 6.6454 per product and 4,786 whole-set successes.

The ordinary control applies the same bit guesses to the larger factor q at positions j+2. The exponent control applies them to E(q) at the selected j. For k positions the uniform independent-coordinate baseline has success 2^−k. Its expected cohort hit count is the sum of those probabilities over issued forecasts. The signed unit-group reflection is a theorem about un-ordered, uniform odd residues. Size and ordering in the prime data are handled by empirical scoring.

## Programs, data and outputs

| File | Contents |
| --- | --- |
| checkpoints.py | Exact carry transitions, optimal selection, contiguous optimization and the former all-difference rule |
| budgets.py | Guaranteed lower and upper bounds on the maximum count for an individual public input |
| unit_coordinate.py | Odd-unit signed base-5 exponent from the preceding experiment |
| experiment.py | Forecast freezing, validation and scoring |
| structure.py | Independent verification of the component shape on every primary mask |
| verify.py | Exhaustive small-word comparisons with every subset and truth assignment, carry transitions and ordinary-bit symmetry |
| precision.py and results/public_precision.csv | Availability and held-out outcomes for the best public single-bit forecast at near-certain thresholds, with the binary-run probability bound |
| scaling.py | Independent uniform public sums from 32 to 16,384 eligible positions, analytic bounds and exact optimization through 4,096 positions |
| fresh/public_fresh.tsv and fresh/private/labels.tsv | New public products, source groups, ordered factors and generator labels |
| inputs/previous_public.tsv and inputs/previous_labels.tsv | Separate replication inputs |
| inputs/prior_ids.txt.gz | Previous product hashes used for nonoverlap |
| results/*_frozen.tsv.gz | Every public mask, assignment, probability, count of implied transitions and marginal-budget bounds |
| results/*_case_scores.tsv.gz | Per-product whole-set and both individual-control outcomes |
| results/scores.csv and results/lengths.csv | Counts by cohort, source, method and cardinality |
| results/component_checks.csv | Relations, implied relations, equality/difference counts and number of contiguous components |
| results/first_examples.json and results/first_case_steps.csv | First case, in original public order, with observed outcomes and conditional probabilities |
| results/scaling.csv | Average count, exact or bracketed, on 256 independently sampled public words per width |
| results/exact_checks.csv and results/reflection_checks.csv | Complete finite verification counts |
| results/comparisons.json, results/freeze.json and results/primality.txt | Paired cardinality comparisons, frozen digests and additional primality checks |

The brackets in scaling.csv are pointwise certificates, averaged across the sampled inputs. They differ from statistical confidence intervals for the population mean. Bounds use the most recent 64 public bits to enclose each marginal error, with an exact-arithmetic fallback in threshold comparisons. The theoretical population bound follows from the proof and is independent of the simulations.

Use `sha256sum -c SHA256SUMS` to verify the delivered files. Regenerating a gzip container or PDF can change metadata timestamps without changing its numerical content.
