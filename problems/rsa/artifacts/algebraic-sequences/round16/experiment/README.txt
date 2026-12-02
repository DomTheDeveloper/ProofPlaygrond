FORWARD GRAPH-TO-GRAPH AND PATH-TO-PATH CENSUS
By Dom the Developer

Scope and inputs
----------------
The input domain is the hard-coded primes in the 3-, 4-, 5-, and 6-bit intervals:
  3 bits: 5,7
  4 bits: 11,13
  5 bits: 17,19,23,29,31
  6 bits: 37,41,43,47,53,59,61.
Every distinct unordered pair within each interval is generated forward,
with p>q and N=p*q. This gives 1+1+10+21=33 known pairs. Graph construction
uses their known factor words. It is not a construction from an unknown N,
a blind recovery experiment, or an arbitrary-input solver. No RSA data or
prime above 63 is accessed.

Graph definition and validation
-------------------------------
For operand width b let m=2b and use the canonical accepted words
  w0=p||q, w1=q||p,
with each operand padded to exactly b bits. Bit positions are counted from
the left starting at 1. Let a,d be the first and last differing word positions.
At each layer, known live prefixes with equal sets of continuation words
are merged. Missing transitions reject. The accepting terminal is shared.
The two routes are distinct edge-label words, not two different terminals.

The resulting live graph has
  V=m+1+d-a vertices and E=V edges,
and exactly two vertices at layers a through d-1, one at every other layer.
The source, accepting terminal and layers are distinguished. In the topology
comparison, bit labels and numerical N/p/q labels are ignored. Within this
family the topology key is (m,a,d); labelled languages retain the actual bits.

Every binary word of the appropriate finite length is evaluated on each
graph and compared with its supplied two-word language. All 96,576 word
checks pass. This validation is exhaustive within the fixed catalogue.

Measured catalogue counts
-------------------------
  forward_prime_pairs: 33
  distinct_unlabelled_topologies: 18
  distinct_labelled_languages: 33
  topology_groups_with_multiple_cases: 8
  largest_topology_group: 6
  live_vertices_across_all_graphs: 626
  same_width_graph_pair_comparisons: 255
  same_topology_comparisons: 28
  same_topology_and_product_bit_length_comparisons: 22
  common_layerwise_xor_comparisons: 9
  same_topology_without_common_layerwise_xor: 19
  distinct_G_polynomials: 12

All 18 topology groups, every labelled graph, every path trace and all 255
same-width graph comparisons are retained in results.json. For each of the
28 same-topology comparisons, an explicit layerwise vertex bijection and
edge bijection is checked. It preserves topology while allowing known
per-edge bit relabelling. No graph isomorphism is asserted between cases
with different topology keys.

Topology groups
---------------
(m,a,d)      Members  Forward products
(6, 2, 5)           1  35
(8, 2, 7)           1  143
(10, 2, 7)          1  713
(10, 2, 8)          2  493, 589
(10, 2, 9)          3  527, 551, 667
(10, 3, 8)          1  437
(10, 3, 9)          1  391
(10, 4, 9)          2  323, 899
(12, 2, 8)          2  1961, 2537
(12, 2, 9)          1  2257
(12, 2, 10)         3  2173, 2501, 2773
(12, 2, 11)         6  2183, 2279, 2419, 2491, 2623, 2867
(12, 3, 9)          1  3233
(12, 3, 10)         1  1517
(12, 3, 11)         3  1591, 1739, 3127
(12, 4, 10)         1  2021
(12, 4, 11)         2  1927, 3599
(12, 5, 11)         1  1763

Precise path transport
----------------------
For two same-width known pairs, define hp=p XOR p_next and hq=q XOR q_next.
The first path edits by hp||hq and the second by hq||hp. These exact word
identities are checked for every same-width comparison. They use both known
endpoint pairs and do not infer an edit from an unknown target product.

A more restrictive transport uses one XOR bit per position identically on
both complete words. It exists exactly when
  (p XOR q)=(p_next XOR q_next).
For canonical path alignment the mask is h||h, where hp=hq=h. As an unordered
two-word language there are two valid masks when the condition holds, one
for each path alignment. The checker tests all possible mask candidates:
the first source word must map to one of the two supplied target words.
This yields 9 pair comparisons with such a common mask.

Fixed same-topology collision
-----------------------------
N=551 has (p,q)=(29,19); N=667 has (p,q)=(29,23). Both products have 10 bits,
and both live graphs have key (10,2,9), with 18 vertices. Their operand XOR
differences are 14 and 10, so no common layerwise XOR mask can transport both
words simultaneously. This does not rule out broader transformations: the
explicit graph isomorphism with branch-dependent edge relabelling is saved.

Their canonical word edits are
  1110110011 -> 1110110111, mask 0000000100, changed position 8;
  1001111101 -> 1011111101, mask 0010000000, changed position 3.

For contrast, the known pairs for N=527 and N=551 both have operand XOR 14.
Their canonical common mask is 0001000010 (00010 repeated in both halves).
The exact transport is checked. These examples distinguish topology,
branch-dependent relabelling, and one common positionwise XOR operation.

G-polynomial differences
------------------------
Using the already known generated q, set G_N(z)=sum_{j=0}^{q-2}z^j.
For every same-width comparison and every consecutive sorted-N transition,
the code checks exact integer coefficient arrays for
  (1-z)(G_Nnext-G_N)=z^(q-1)-z^(q_next-1).
If q_next differs from q, the difference is a contiguous block of
abs(q_next-q) coefficients, all with sign(q_next-q), starting at exponent
min(q,q_next)-1. At z=1 its value is q_next-q. For equal q it is zero.
All these coefficients are retained; no rational evaluation at z=1 is used.

Consecutive products
--------------------
All 33 products are sorted by N, giving 32 transitions: 29 within a fixed
operand width and 3 across width boundaries. Different word lengths are
marked explicitly; no fixed-length transport is claimed across them.
G differences and the product identity
  delta_N=q*delta_p+p*delta_q+delta_p*delta_q
are still checked at every transition. The consecutive G differences also
telescope exactly to the last G minus the first.

N -> N_next       delta_N  delta_q   Width changes?
  35 -> 143           108        6   True
 143 -> 323           180        6   True
 323 -> 391            68        0   False
 391 -> 437            46        2   False
 437 -> 493            56       -2   False
 493 -> 527            34        0   False
 527 -> 551            24        2   False
 551 -> 589            38        0   False
 589 -> 667            78        4   False
 667 -> 713            46        0   False
 713 -> 899           186        6   False
 899 -> 1517          618        8   True
1517 -> 1591           74        0   False
1591 -> 1739          148        0   False
1739 -> 1763           24        4   False
1763 -> 1927          164        0   False
1927 -> 1961           34       -4   False
1961 -> 2021           60        6   False
2021 -> 2173          152       -2   False
2173 -> 2183           10       -4   False
2183 -> 2257           74        0   False
2257 -> 2279           22        6   False
2279 -> 2419          140       -2   False
2419 -> 2491           72        6   False
2491 -> 2501           10       -6   False
2501 -> 2537           36        2   False
2537 -> 2623           86        0   False
2623 -> 2773          150        4   False
2773 -> 2867           94        0   False
2867 -> 3127          260        6   False
3127 -> 3233          106        0   False
3233 -> 3599          366        6   False

Signs of delta_q: {'positive': 15, 'zero': 11, 'negative': 6}.
In particular the smaller factor is not monotone in this sorted catalogue:
437=23*19 precedes 493=29*17, while q drops from 19 to 17. This explicit
counterexample refutes monotonicity; the transition data do not establish
a predictive rule for unknown factors. All G labels and word edits used
here come from the known forward-generated prime pairs.

Reproduce and interpret
------------------------
Run ordinary Python 3 with no arguments:
  python3 problems/rsa/code/algebraic-sequences/round16/experiment/forward_graph_census.py
Run from the repository root.

The program uses the standard library and writes only its own results.json.
It records a source SHA256 and a diagnostic elapsed time, excluding final
JSON output. These measurements describe a bounded forward structural
study, not solver speed or RSA scaling. Rerunning changes the timing field.
The data prove the stated finite checks; unbounded mathematical claims
require the separate accompanying proofs. No novelty claim is made.

Publication layout: full results are stored as results.json.gz; rerunning emits
results.json in this artifact directory. The canonical source is under code/.
