CORRELATED BIT ROUTES: EXACT TWO-WORD REPRESENTATION
By Dom the Developer
Research checkpoint: 2026-12-02

STATUS

Proved in Lean: every pair of distinct natural numbers p,q >= 2 has a local
constraint graph on exactly the bit positions of N=p*q whose accepted bounded
natural values are precisely p and q. Each value of one existing pivot bit has
exactly one completion. This applies to all distinct prime pairs. Equal factors
give one distinct accepted value.

The construction uses supplied p and q. It does not derive the correct graph
efficiently from N alone. The two solutions are assignments to bit vertices,
not two ordinary paths distinguished solely by their vertex sequences.

Also proved in Lean: the graph's common/differing labels determine p+q, and
the exact sum together with N determines the factors by an integer-square-root
decoder. The sparse XOR edges are unnecessary to this arithmetic decoder.

Measured: a separate deterministic N-only multiplication-bit search recovered
all 496 products of unordered prime pairs at most 127, including unequal
widths, even factors, and prime squares. Every failed search node is counted.
This bounded result does not establish an efficient general factoring method.

No polynomial bound on candidate-layer width is assumed or pursued here.

1. THE CONSTRAINT GRAPH AND ITS COMPLETE PROOF

Let n=bitlength(N). Use exactly the vertices 0,...,n-1. A vertex retains the
observed input bit N_i and has one proposed factor bit x_i. There are no extra
Boolean variables or vertices. Pad p and q to n bits.

Let C be the positions where p_i=q_i and D the positions where p_i!=q_i.
If p!=q, choose a pivot j in D. Add the following local constraints:

  x_i=p_i                           for i in C;
  x_i XOR x_j = p_i XOR p_j          for i in D excluding j.

The equation at j would be a tautology, so it is not an actual self-loop.
There are n-|D| unary pins and |D|-1 nontrivial binary equations, hence n-1
constraints in total. The pivot is an existing bit, not an auxiliary selector.

If x_j=p_j, every binary equation forces x_i=p_i. The common pins complete p.
If x_j=q_j, every differing bit flips relative to p, so the equations and pins
complete q. Booleanity leaves no third value for x_j. Both words satisfy every
constraint. Therefore the full solution set is exactly {p,q}.

The explicit data structure has a pivot position, a fixed-bit option at every
position, and an XOR parity at every position. Decoding takes only those data
and the chosen pivot value. It does not take p or q. One pass through the
positions emits the selected word. The construction of the data, however,
does take p and q; this distinction is part of the theorem's scope.

When p=q, all positions are pinned. There is one output word, and only the
already pinned pivot value has a consistent completion. Two distinct outputs
would be an incorrect claim for a prime square.

The strongest specialization in ProductBitGraph.lean states the result for
every distinct p,q>=2 and then derives the prime case. Bounded acceptance uses
m<2^n so that arbitrarily large integers sharing the same low n bits cannot
count as extra outputs. The stored N bits are retained explicitly at the same
vertices. They are not used as an oracle for the pair-derived constraints.

2. WHY THE CORRELATIONS ARE NECESSARY

Consider any system consisting only of fixed unary and binary constraints on
the original bit variables. Suppose both p and q satisfy it. Consider a cut
of D, the differing positions, into two nonempty groups.

If no binary edge connects the groups, choose p's bits in one group and q's
bits in the other. Keep all common bits unchanged. Every unary constraint
still sees a value from an accepted word. Every binary constraint sees either
a pair from p or a pair from q: a common endpoint has the same value in both,
and no edge crosses the cut between differing positions. Thus the mixed word
also satisfies the whole system. It differs from both p and q.

Consequently, exactly-two pairwise systems must connect the differing
positions across every nontrivial cut. PairwiseSplicing.lean proves this cut
obstruction for arbitrary index types and arbitrary unary/binary predicates.
It does not assume that the binary predicates are XOR equations.

For a finite system with h differing positions, the standard connected-graph
edge bound then requires at least h-1 interacting pairs among those positions.
The XOR star attains h-1. The finite edge count is a mathematical corollary
explained here; the Lean module formalizes the more fundamental cut theorem,
not a finite-cardinality edge-count theorem.

For XOR equations taken from p on any graph H on D, write y_i=x_i XOR p_i.
Every edge equation becomes y_i=y_j. Thus one Boolean choice per connected
component gives every solution exactly once. If H has c components, there are
exactly 2^c solutions. Connecting D reduces this to exactly two.

3. WHAT BIT ORDER DOES IN THE ADJACENT-PAIR MODEL

Choose any order of the original positions. At each position permit the bits
seen in p or q, and between consecutive positions permit exactly their two
pairs from p and q. Let r be the number of runs of differing positions in
this order.

Consecutive differing positions must use the same orientation (all p or all
q). A common position has an identical value in both words and separates
independent orientation choices. Every differing run can therefore choose
one of two orientations independently. This is a bijection between accepted
words and r Boolean choices, proving exactly 2^r accepted assignments.

Reversing the order preserves r. Other permutations can change r. Placing
all common positions first and all differing positions consecutively gives
r=1 for distinct words. That order uses the differing-position mask and is
therefore still a construction from the known pair.

Examples from exact enumeration, with positions indexed from the low bit:

  p,q       N     D            RTL/LTR assignments
  7,11      77    {2,3}        {7,11}
  7,13      91    {1,3}        {5,7,13,15}
  3,41      123   {1,3,5}      {1,3,9,11,33,35,41,43}
  11,13     143   {1,2}        {11,13}
  3,3       9     {}           {3}

Middle-out gives four assignments for both 3,41 and 11,13, improving the first
example and worsening the second. Hence middle-out is not universally better.
The script adjacent_examples.py checks these examples; adjacent_results.json
records every order and accepted assignment. The general 2^r counting proof
above is a mathematical proof, not a Lean counting theorem in this package.

4. THE GRAPH LABELS ALREADY DETERMINE THE SUM

Give a common-zero position weight 0, a differing position weight 1, and a
common-one position weight 2. The weight at i is exactly p_i+q_i. Therefore

  S = sum_i weight_i * 2^i = p+q.

Equivalently, with A=p AND q and X=p XOR q,

  S=X+2*A.

This is ordinary integer addition of weighted digits, so carries are already
accounted for. It is not bitwise XOR of the two masks.

For p>=q, set D=sqrt(S*S-4*N), using the integer square root. Since

  S*S-4*N=(p-q)*(p-q),

the exact decoder returns ((S+D)/2,(S-D)/2)=(p,q). This includes p=q. Lean
proves the sum identity, the square-root identity, the complete sum decoder,
and the composition from the graph's retained labels. No prime assumption is
needed for these identities. NumericGraphDecoder.lean closes the chain from
the actual natural factors to their padded bit words and back to (p,q).

For N=77 with factors 11 and 7, the common-one mask is 3 and differing mask is
12. Thus S=12+2*3=18, the discriminant is 16, and the factors are (18+4)/2=11
and (18-4)/2=7.

This pinpoints the remaining inverse problem. Computing these exact labels
from N already supplies enough information to factor N. The representation
theorem gives a simple local decoder; it does not solve extraction of the
data that decoder needs. A fast method for the exact sum would also suffice.

5. N-ONLY EXPERIMENT: ALL PRIME PAIRS THROUGH 127

The function solve_from_N(N) in general_bit_search.py receives only N. It
uses no factor values, prime list, trial division, or preconstructed graph.
The implementation is limited to products of at most 16 bits. Its test set
reaches 14 product bits. No balance or oddness promise is used.

If N has L bits and a,b>=2 have widths wa,wb, then wa+wb equals L or L+1.
The solver visits every ordered width pair with that property, fixes leading
bits, and assigns the remaining operand bits right to left. Each partial
assignment is filtered by:

  - product lower/upper bounds obtained by setting unknown bits to zero/one;
  - product congruence from fully fixed low operand prefixes.

These filters are necessary conditions, not perfect viability tests. Full
assignments are accepted only when their product is N. SearchCertificates.lean
proves the number-theoretic soundness of both arithmetic filters and proves
that the proper factor certificates of a semiprime are exactly (p,q),(q,p).
It is not a formal verification of the Python interpreter or the complete
search implementation.

Recorded results:

  Products tested and completed:                    496 / 496
  Distinct-prime cases with exactly two outputs:    465 / 465
  Prime squares with exactly one output:             31 / 31
  Ordered width pairs tried:                       8,352
  Recursive calls, including rejected branches:   237,080
  Product-interval prunes:                         74,797
  Product-congruence prunes:                       82,940
  Largest individual search:                       1,263 calls (N=13081)

Examples: N=4 returns (2,2); N=6 returns (2,3),(3,2); N=123 returns
(3,41),(41,3); N=254 returns (2,127),(127,2); N=16129 returns (127,127).
The prime list is used only by the test generator; expected factors are used
only after each completed solve to check the results.

Exactly two returned solutions does not mean exactly two histories visited.
All attempted width roots and all pruned recursive nodes are included above.
These small experiments provide no asymptotic runtime bound.

6. SEPARATE TRAVERSAL-ORDER DIAGNOSTIC

correlated_experiment.py uses the narrower promise of equally wide odd factors
to compare three fixed orders. It covers all distinct equal-width prime pairs
with 3 through 7 operand bits plus 10 fixed 8-bit pairs: 121 inputs and 363
completed searches. Every run returned the two correct orientations.

Mean recursive calls, including failed branches:

  Operand bits    Cases       RTL        LTR       Middle-out
       3            1          5.0        5.0          5.0
       4            1         13.0       13.0         13.0
       5           10         26.2       26.6         31.0
       6           21         55.1       56.6        101.2
       7           78        107.2      114.9        325.6
       8           10        209.4      239.0       1138.6

RTL had the lowest aggregate node count for these filters. Middle-out often
delayed fixing a usable low prefix. These are measured finite costs, not a
universal theorem about traversal order or a proof of any complexity class.

The same script separately builds known-factor XOR graphs and exhaustively
checks all candidate words. It checked 1,653,056 assignments across 121 such
graphs and accepted exactly the two supplied words in each. This check is
explicitly nonblind and must not be counted as N-only recovery evidence.

7. FILES AND REPRODUCTION

CorrelatedBitRoutes.lean is the standalone combined source. It imports only
Std. The original modules are included for review. Audit.lean prints axiom
dependencies of every public theorem in the combined source. verify.py builds
the standalone file, checks complete audit coverage, rejects sorryAx, and
allows only Lean's standard propext, Classical.choice, and Quot.sound.

Use Lean 4.35.0:

  python verify.py --lean /path/to/lean
  python general_bit_search.py
  python correlated_experiment.py
  python adjacent_examples.py

verification.json and verification.log record the actual compiler run and
source hash. SHA256SUMS.txt covers the packaged source, scripts, data, and
verification outputs. The archive contains no compiled .olean files.

The original fast N-only route-construction conjecture remains unproved.
No theorem in this package assumes the existence of a fast selector and then
reports that assumption as a constructed algorithm.

8. PATHS FORWARD

The most direct remaining target is a deterministic N-only procedure that
extracts the exact fixed/differing labels or merely the exact sum p+q. The
decoder and its correctness are already available. Total cost must include
the extraction step and every speculative branch or precomputation.

A second route is to strengthen the N-only partial-bit tests until they can
choose a globally extendable branch without exhaustive failed search. An
unambiguous successful completion is already proved; finding it efficiently
is the additional obligation. A universal runtime result requires one fixed
algorithm and a bound in the input bit length, not a separate algorithm or
hidden advice for each N.

The demonstrated advances are local exactness, a necessary correlation
condition, exact arithmetic decoding, and complete bounded recovery tests.
Efficient extraction from N remains the open part of this construction.
