EXHAUSTIVE BIT CONSTRUCTIONS
Coverage, exact minima, an all-width pattern, and optimal bounded lookup
By Dom the Developer
2026-12-02

MAIN RESULT

The requested sequence has been completed in an explicit local-constraint
model: enumerate all constructions at small widths, prove enumeration coverage,
certify finite optima, identify a formula, prove it for every width, and prove
a linear structural-work bound for an executable optimal constructor.

For two distinct n-bit words with h differing positions, the exact minimum
number of active unary/binary Boolean relation tables is

  K(n,h) = h - 1 + ceil((n-h)/2).

For one target word, including equal factors, the exact minimum is ceil(n/2).
These are Lean theorems for all widths, not extrapolations from finite data.

A second model supplies actual N-only small-input evaluation: every semiprime
below 256 is covered by a fixed factor lookup tree. Its seven worst-case input
bit queries and 81 internal tree nodes are optimal among finite bit-query
trees correct on this domain. Its precomputed factor table is explicitly
part of the construction and is not free.

These are precise model-specific optimality results. They do not assert
optimality among every possible factoring algorithm, and do not establish
uniform fast N-only extraction at arbitrary input sizes.

1. WHAT 'EVERY CONSTRUCTION' MEANS

Model A uses exactly n original Boolean variables and no auxiliary variables.
There is one unary truth table per variable and one binary truth table per
unordered pair of distinct variables. Unary tables have four possible values;
binary tables have sixteen. The full table means no restriction. A solution
must satisfy all tables. Cost is the number of nonfull tables.

This includes arbitrary unary and binary predicates, arbitrary topology,
cycles, disconnected graphs, and implications. It is broader than XOR stars
or adjacent-bit chains. Multiple constraints on one scope can be conjoined
into its single truth table. Higher-arity predicates, extra variables, arbitrary
arithmetic instructions, and ordinary topological path counts are different
models and are not included in this enumeration claim.

The raw number of canonical systems is

  4^n * 16^(n choose 2) = 2^(2*n*n).

ExhaustiveModel.all_systems_complete proves for every n and every System n
that the system occurs in the enumerator. every_scope_listed and
every_atom_listed cover each coordinate; enum_functions_complete covers every
assignment of its truth-table bits. Scope uniqueness is also proved for every
width. Kernel checks confirm scope counts 1,3,6,10 and truth-bit counts
2,8,18,32 at widths 1,2,3,4.

Model B is the datatype SmallLookup.Tree: a leaf stores a constant factor pair;
an internal node queries an input bit and chooses one of two subtrees. It
allows adaptive and repeated queries and arbitrary bit indices. Its formal
optimality statements quantify over every finite tree, not just the trees
visited by the external synthesizer.

2. ACTUAL EXHAUSTIVE SEARCH AND THE LOSSLESS REDUCTION

Literal enumeration without pruning:

  Variables     Literal systems enumerated     Realizable solution sets
      1                      4                           4
      2                    256                          16
      3                262,144                         166

Total literal systems actually enumerated: 262,404.

There are 4,294,967,296 literal four-variable systems. This work does NOT claim
to have run all of those literal encodings. Instead it proves an exact
reduction for the optimization problem.

Given target words u,v and any system accepting exactly them, replace every
active table with the exact projection of {u,v} onto that table's coordinates.
Every target survives. No additional word can be introduced, because the new
table only removes allowed rows. Inactive tables remain full. Cost cannot
increase. Therefore an optimal system exists among these normalized systems.

Only the support subset now varies: choose which of n+(n choose 2) scopes are
active. This gives 2^(n+(n choose 2)) support flags. At width four this is 1,024.
All 1,024 supports were checked for every one of the 120 distinct target pairs,
for 122,880 four-bit support checks. This rules out cheaper constructions in
the entire original four-variable table class through the proved reduction.

Across widths 1 through 4, all 155 distinct word pairs and all 30 singleton
targets were investigated. The script also checked all 32,768 five-variable
supports for each representative (0,2^h-1), h=1,...,5, and singleton zero.
Those five-bit examples are representatives, not an all-pairs five-bit run.
Total normalized support subsets checked across these runs: 338,262.

Python results and all witnesses are in exhaustive_results.json. Separately,
FiniteOptimality.lean performs kernel computation of the optimality checks
for EVERY target pair at widths 1,2,3,4. Its lower-check theorem quantifies
over arbitrary original systems using normalization. Its upper-check theorem
extracts an attaining witness. Thus finite minima do not depend on trusting
the Python output.

3. THE PATTERN AND ITS ALL-WIDTH PROOF

Let D be the positions where u and v differ and C the common positions.
Write h=|D|, c=|C|, so h+c=n.

LOWER BOUND, PART ONE: at least h-1 differing-differing tables.

If active binary constraints do not connect D, switch one whole connected
group to its u bits and another to its v bits. Common coordinates are
unchanged. Every unary or binary constraint still sees a local assignment
from an accepted word, but the complete word differs from both targets.
Therefore exact-two systems must cross every nontrivial cut of D.

The finite connected-graph edge bound is proved from scratch in Lean using
successive endpoint-label merges. Every merge can destroy at most one old
fixed-point label. Starting with h fixed points and ending with at most one
requires at least h-1 listed edges. No unproved rank or connectivity-count
assumption is used.

LOWER BOUND, PART TWO: at least ceil(c/2) other active tables.

Every common coordinate must occur in an active table. Otherwise flipping
just that bit of u gives a new accepted word. A differing-differing table
contains no common coordinate, and every other table touches at most two.
Hence at least ceil(c/2) non-DD active tables are needed. These tables and the
DD tables form a disjoint partition of active cost, so the lower bounds add.

MATCHING CONSTRUCTION.

Choose an existing differing bit as pivot. Connect every other differing
position to it with the parity equation inherited from u. This uses h-1
binary tables and has the two consistent orientations u and v on D.
Pair up the common positions and use one singleton-row binary table to pin
both coordinates in each pair. An odd leftover gets a unary pin. This uses
ceil(c/2) tables. The complete system accepts exactly u,v.

The construction attains the lower bound, proving the exact minimum. For
equal targets, pair all n positions; ceil(n/2) tables are both necessary and
sufficient. Width zero is also handled by the formalization.

The central actual-model theorem is
ModelUpperBound.exact_minimum_active_tables. The inclusive equal-target theorem
is exact_minimum_including_equal. MainResults.optimal_pattern_all_widths
connects the finite-check formula to the universal theorem.

4. RESULTS AND AN ORIGINAL-PRODUCT-BIT EXAMPLE

  n     h     Distinct target pairs tested     Minimum active tables
  1     1                  1                            0
  2     1                  4                            1
  2     2                  2                            1
  3     1                 12                            1
  3     2                 12                            2
  3     3                  4                            2
  4     1                 32                            2
  4     2                 48                            2
  4     3                 32                            3
  4     4                  8                            3

For N=15, the product has four bit positions. Its padded factor words are
3=0011 and 5=0101. Differing positions are 1,2; common positions are 0,3.
Two binary tables suffice:

  (x_0,x_3)=(1,0),
  x_1 XOR x_2=1.

The only assignments are 0011 and 0101. Two is the exact minimum among all
4,294,967,296 four-variable truth-table systems. The normalized optimum for
this pair is unique. factor_words_of_15_optimal certifies the minimum in Lean.

For N=77, use its actual seven bit positions. The words 7 and 11 differ at
positions 2,3 and agree at the other five. The exact optimum is four tables:

  x_2 XOR x_3=1,
  (x_0,x_1)=(1,1),
  (x_4,x_5)=(0,0),
  x_6=0.

The previous star plus one unary pin per common coordinate used six tables.
Pairing common pins saves exactly floor(c/2) tables, as proved in Lean.

5. HIGHER WIDTHS AND CONSTRUCTION EFFICIENCY

The all-width theorem is a mathematical proof about arbitrary n. It does not
infer universal correctness from the five-bit data.

BuildWork.lean supplies an executable sparse builder whose actual recursive
branches record inspections and scope emissions. It proves:

  inspections = n;
  emitted scopes = K;
  inspection/emission events = n+K <= 2n;
  including one bounded truth-table fill per scope, work units <= 3n;
  truth-table contents stored <= 4n bits.

The endpoint indices are additional storage: the 4n bound counts table bits,
not a complete graph serialization. A sparse representation uses O(n) indexed
records, or O(n log n) bits when indices are stored explicitly.

These are structural operation bounds for supplied Boolean arrays with direct
indexed access. They are not literal CPU instruction counts or a bit-level
Turing-machine runtime theorem. The constructor receives the two endpoint
words. Extracting those endpoints or equivalent labels from N remains a
different algorithmic task.

For distinct words the optimal size obeys floor(n/2)<=K<=n-1. The case h=n
attains n-1. Thus the representation has linear size and its active-table
count is exactly optimal in this model.

6. N-ONLY LOOKUP: COMPLETE SEMIPRIME DOMAINS THROUGH EIGHT BITS

The online evaluator receives only N and follows the fixed synthesized tree.
The tree's leaf constants contain the factors, produced offline. The dynamic
program tries every nonconstant next input-bit query and memoizes the viable
input set and remaining query bits. Formal optimality does not rely on trusting
that synthesis search: a universal lower bound independently matches each tree.

  Bound N<     Semiprimes     Optimal worst-case queries     Internal nodes
      8            2                    1                         1
     16            6                    3                         5
     32           10                    4                         9
     64           22                    5                        21
    128           42                    6                        41
    256           82                    7                        81

SmallLookupCoverage.lean proves that each table contains exactly every sorted
prime factorization below its bound. Its primality checker is proved equivalent
to the ordinary divisor definition. Every prime square is included.

If M distinct outputs are required, every correct finite binary query tree
needs at least M leaves, hence at least M-1 internal nodes. A depth-d tree has
at most 2^d leaves. The displayed trees attain ceil(log2 M) in each case.
An additional truncation argument proves the lower bound for ACTUAL query
counts on promised inputs, not merely syntactic depth on unreachable branches.

MainResults.factors_below_256_correct returns the larger factor first.
Examples include 15 -> (5,3) and 249 -> (83,3).

The eight-bit run inspected 5,167 memoized DP states and 10,887 candidate next
queries. Its particular fixed-n serialization has 1,718 bits, excluding decoder
overhead; compact JSON uses 5,459 bytes. These serialization sizes are measured
representations, not minimum-bit-storage theorems. Offline table creation and
synthesis times, per-input online queries, and verification time are recorded
separately in small_lookup_results.json. Peak memory was not measured.

The seven-query result is a finite lookup optimum. It does not imply that a
uniform algorithm can build analogous factor tables efficiently at large n.

7. REPRODUCTION AND TRUST

ExhaustiveBitConstructions.lean is the standalone combined source importing
only Std. The original modules are included for review. Use Lean 4.35.0:

  python verify.py --lean /path/to/lean
  python exhaustive_constraints.py
  python small_lookup.py

The exhaustive four-bit kernel computation may dominate compilation time.
verify.py checks standalone compilation, audit coverage of every public
theorem, and all axiom dependencies. It rejects admitted proofs, added axioms,
and native_decide. Only propext, Classical.choice, and Quot.sound are allowed.
verification.json and verification.log record the actual run and source hash.
SHA256SUMS.txt covers the bundled sources, data, scripts and verification logs.

The Python enumeration is independently useful evidence; its full execution
is not asserted to be a formally verified Python interpreter run. Lean checks
enumeration completeness, finite optima, universal optima, lookup correctness,
semantic coverage, operation accounting, and universal lookup lower bounds.

8. PATHS FORWARD

The local representation search has an exact answer: use a tree on differing
positions and paired pins on common positions. Repeating larger exhaustive
searches cannot improve that table-count optimum within this class.

The next N-only target is shared computation that generates the correct labels
or p+q without retaining a separate factor answer at each leaf. For that task,
choose another explicit instruction set and charge arithmetic, memory, table
construction and output costs. Exhaustive small synthesis can then be paired
with a completeness proof for that new class, just as done here.

No new assumption should supply the exact differing mask, factor sum, pivot
parities, or viable branch for free. Their efficient extraction is the remaining
general factoring obligation. The present package proves representation and
bounded lookup optima, including their costs, without claiming that extraction.
