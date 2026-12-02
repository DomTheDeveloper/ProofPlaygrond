N-ONLY LOW-XOR-BIT AND JOIN-COORDINATE VALIDATION
By Dom the Developer

Scope
-----
The separate predictor module inspects only N. It has no imports, factor
lookup, graph lookup, or file access. Its numerical cap is 3599 and its
derived operand-width cap is 6 bits. The validator uses only the existing
33 fixed forward-generated prime pairs and rejects command-line arguments.
The reference factor and graph labels are used for validation only, after
all N-only predictions have been computed. No old output is modified.

Conditional domain and coordinate
---------------------------------
The equal-width promise is required: N=pq, with distinct odd primes p,q
having the same b-bit length. It gives b=ceil(bit_length(N)/2). Let d be the
last differing position of the two 2b-bit words p||q and q||p, counted from
the left starting at 1. Equivalently, d=2b-v2(p-q). This is a structural
coordinate; computing it does not return either factor.

Predictor rules
---------------
The predicted low three bits of the operand XOR are
  (p XOR q) mod 8 = (N-1) mod 8.
The join rule is
  N mod 4=3: d=2b-1 exactly;
  N mod 8=5: d=2b-2 exactly;
  N mod 8=1: d<=2b-3.
The last branch always returns a bound, even when that bound happens to be
tight in the finite reference catalogue. It does not claim an exact join
position for every input in that residue class.

Results
-------
All 33 derived widths and all 33 low-three-XOR predictions agree with the reference.
Exact join predictions: 28 (20 from mod 4=3; 8 from mod 8=5).
Upper bounds: 5, all valid; 3 tight and 2 strict in this catalogue.

N mod 8 populations: {'1': 5, '3': 9, '5': 8, '7': 11}
Predicted low-three-XOR populations: {'0': 5, '2': 9, '4': 8, '6': 11}

Full prediction table
---------------------
N      Nbits   b   Nmod 8   XORlow3   Prediction   Actual d
35         6   3       3       010          d=5          5
143        8   4       7       110          d=7          7
323        9   5       3       010          d=9          9
391        9   5       7       110          d=9          9
437        9   5       5       100          d=8          8
493        9   5       5       100          d=8          8
527       10   5       7       110          d=9          9
551       10   5       7       110          d=9          9
589       10   5       5       100          d=8          8
667       10   5       3       010          d=9          9
713       10   5       1       000         d<=7          7
899       10   5       3       010          d=9          9
1517      11   6       5       100         d=10         10
1591      11   6       7       110         d=11         11
1739      11   6       3       010         d=11         11
1763      11   6       3       010         d=11         11
1927      11   6       7       110         d=11         11
1961      11   6       1       000         d<=9          8
2021      11   6       5       100         d=10         10
2173      12   6       5       100         d=10         10
2183      12   6       7       110         d=11         11
2257      12   6       1       000         d<=9          9
2279      12   6       7       110         d=11         11
2419      12   6       3       010         d=11         11
2491      12   6       3       010         d=11         11
2501      12   6       5       100         d=10         10
2537      12   6       1       000         d<=9          8
2623      12   6       7       110         d=11         11
2773      12   6       5       100         d=10         10
2867      12   6       3       010         d=11         11
3127      12   6       7       110         d=11         11
3233      12   6       1       000         d<=9          9
3599      12   6       7       110         d=11         11

The five bound-only cases are N=713,1961,2257,2537,3233. Their bounds are
7,9,9,9,9 respectively, while actual d values are 7,8,9,8,9. The two strict
bounds are 1961 and 2537. Full ground-truth words, factors, v2(p-q), residue
values, predicted bits, and bound slack are retained in results.json.

Fixed mod 16 extrapolation counterexample
----------------------------------------
Both of these existing cases have N mod 16=7, eleven-bit products, and
six-bit operands:
  1591=43*37, with (43 XOR 37) mod 16=14;
  1927=47*41, with (47 XOR 41) mod 16=6.
For both, (N-1) mod 16=6. Thus the direct mod 16 analogue is false for 1591.
More generally the observation consisting only of N mod 16, product bit
length, and operand bit length cannot determine the four low XOR bits on
these cases, because identical observations require different outputs.
This is a narrow observation-model counterexample. It does not rule out
methods that inspect other bits or the complete value of N. Both examples
remain inside the original 33-case domain; no new target was added.

Reproduce
---------
Run ordinary Python 3 from the repository root, with no arguments:
  python3 -B problems/rsa/code/algebraic-sequences/round16/product_join/validate_fixed_join.py

The source modules live in problems/rsa/code/algebraic-sequences/round16/product_join.
predictor.py is a pure prediction module. Direct command-line execution
is rejected; it is loaded by the fixed validator. The reference snapshot
is the packaged ../experiment/results.json.gz relative to this evidence
directory. Its decompressed JSON bytes must match the recorded SHA256. The validator checks that hash before and after its read-only use.
The output records source and baseline hashes and Python/platform metadata.
There are no runtime speed, general scaling, novelty, or factor-recovery
claims. This validates a structural-coordinate rule on a fixed tiny domain.

The general O(B)-work and O(log B)-workspace claim belongs to the
streaming construction in the proof note, not an unbounded Python version
or a runtime measurement of this bounded fixture.
