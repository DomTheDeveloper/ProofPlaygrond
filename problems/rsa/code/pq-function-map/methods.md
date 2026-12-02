# How the inputs determine the cost

## A and B · Expressions and their inputs

Let `b = bit_length(N)` and let `m` be the encoded length presented to an inverse. The bit model charges for writing the answer and for arithmetic on large operands. Low bits of an available binary integer can be accessed directly. Schoolbook multiplication and division take O(b²) bit operations, Euclid with a conservative per-division charge takes O(b³), and bisection with square tests also takes O(b³). The bounds describe explicit constructions. They do not assert optimality or measure CPython wall time. A symbolic radical has a fixed degree and a radicand. The ordinary binary encoding of 2ᵖ+2ᑫ has p+1 bits.

| Section | Inputs | Representative observations |
| --- | --- | --- |
| A1 | Product alone | Parity, public modular powers, the indexed prime and the prime-counting function at N. |
| A2 | Product with an experimental extra input | An exact totient yields the sum. A supplied factor yields the complementary factor. |
| B1 | Pair alone | Parities, sum and gap, indexed prime at p, tooth label p, nonempty tooth ordinal π(p)−1. |
| B2 | Pair and product | (N,p+q) and p²q/N have explicit decoding maps. Providing N lets a program use it immediately. |

The 100 fixed rows have individual costs from their supplied inputs, from a given pair, and from a given product. For a pair-dependent row, trial division through the smaller prime followed by evaluation gives a general product-only upper bound (O(√N,b²)) on this balanced promise. That bound includes writing even the long binary output in this particular catalogue. Thus the public tag means *known polynomial bit time*. The A/B examples involving sieving and hints have their own stated costs. [100 cost records](../../artifacts/pq-function-map/complexity.csv) · [A/B examples with worked values](../../artifacts/pq-function-map/input-examples.csv) · [The indexed prime, OEIS A000040](https://oeis.org/A000040)

There are infinitely many expressions. The supplementary language starts with N, p, q, 0 and 1. Its unary operators are parity, integer square root and square. Its binary operators are addition, multiplication, XOR and gcd. For a tree with k nodes, apply a unary operator to a tree of size k−1 or combine ordered trees of sizes i,j with i+j=k−1. Induction on tree size proves this enumerates every finite expression in the specified language. Syntax, including symmetric orderings, is preserved. A displayed cost is for a *fixed expression* as b grows. Its intermediate values have O(b) bits with constants depending on the tree. The evaluation cost is the sum of the child costs and the operator cost on their output widths. Indexed-prime examples are costed separately because output bounds and work can differ. The published prefix has 165 terms through size three, outside the 100 measured functions. [Enumerator](pq_function_map/grammar.py) · [Prefix with inputs, values and complexity](../../artifacts/pq-function-map/expression-grammar.csv)

## C · What connects N to the factors?

| Public or supplied coordinate | Factor-side coordinate | Direction and proof |
| --- | --- | --- |
| N alone | gcd(p+q,24), gcd(p−q,24) | They equal gcd(N+1,24) and gcd(N−1,24) for primes ≥5. Each unit modulo 24 squares to 1. Multiplication by p preserves the gcd and sends p±q to 1±N. One remainder scan costs O(b). |
| N modulo 24 | Local possibilities for the sum | For a possible value a of p modulo 24, q ≡ Na and s ≡ (N+1)a. Enumerating the eight units returns exactly the residues with gcd(s,24)=gcd(N+1,24). This is local feasibility only. |
| √N alone | A range for s=p+q | On 1<p/q≤2 the exact identity s/√N=√(p/q)+√(q/p) gives 2√N<s≤3√(N/2). |
| N and s | Both factors | Recover the ordered roots of X²−sX+N using an integer square root in O(b³) bit operations. An exact test accepts a candidate only if the discriminant is a square and the reconstructed factors multiply to N. |
| N and p²q | p | Exact division by N gives the larger prime in O(b²) bit operations. Obtaining the extra observed value is a distinct computation. |
| C=p concatenated with q | Both factors, then N | Balance forces the suffix width to floor(d/2). Without balance, at most d−1 splits can survive. The identity q²−Cq+10ᵏN=0 also requires C (and its split width) before it recovers q. |

A high singleton rate only describes collisions on the tested inputs. For example, the public value `2^N mod N` has 98.12% singleton pairs. The experiment supplies neither an inverse on those pairs nor an improvement in uniform factoring. [Residue table](../../artifacts/pq-function-map/public-residues.csv) · [Lean residue characterization](../../lean/RSA/FunctionMapResidues.lean)

## D · Methods and conditions

Use natural logs in $L_x[\alpha,c]=\exp((c+o(1))(\log x)^\alpha(\log\log x)^{1-\alpha})$. The measured accuracy in this note belongs to the finite graph or prediction experiment specified in its row. The cited algorithms use different models and hypotheses.

| Method or family | Inputs and output | Cost, hypothesis or accuracy |
| --- | --- | --- |
| Trial division and sieving primes | N → a divisor | Testing successive integers through q takes O(q b²) bit operations. A sieve to B enumerates prime candidates with conservative O(B log² B) bit cost. [Handbook, ch. 3](https://cacr.uwaterloo.ca/hac/about/chap3.pdf) |
| Fermat and scaled Fermat | Odd N → difference of squares | Starting at ceil(√N) takes exactly (p+q)/2−ceil(√N)+1 square tests for a distinct odd semiprime. A multiplier changes which divisor pair is close. [NIST DLMF](https://dlmf.nist.gov/27.19) |
| Lehman | N → a factor | The deterministic bounded multiplier and trial-division method has O(N^(1/3)) elementary arithmetic steps on O(b)-bit numbers. [Original paper](https://doi.org/10.1090/S0025-5718-1974-0340163-2) |
| Pollard rho | N → a factor | Under the random-map heuristic the collision scale for a prime factor q is O(√q) modular iterations. This describes a different collision experiment from equal values across input pairs. [Pollard](https://doi.org/10.1007/BF01933667) |
| Pollard p−1 and ECM | N → a factor, with smoothness conditions | With smoothness bound B, stage one of p−1 uses O(B) modular multiplications up to log factors, with success depending on prime powers dividing q−1. ECM varies the group order and has heuristic cost L_q[1/2,√2] times a polynomial in b. [Handbook](https://cacr.uwaterloo.ca/hac/about/chap3.pdf) · [Lenstra](https://annals.math.princeton.edu/1987/126-3/p09) |
| Congruence of squares | N → smooth relations and a divisor | Dixon and continued-fraction methods, the quadratic sieve (including multiple-polynomial variants), and the general number field sieve are related ways to find square congruences. Standard heuristic costs for QS and GNFS are L_N[1/2,1] and L_N[1/3,(64/9)^(1/3)] respectively. [Handbook](https://cacr.uwaterloo.ca/hac/about/chap3.pdf) · [DLMF](https://dlmf.nist.gov/27.19) |
| Deterministic general factorization | N → its prime factors | Harvey and Hittmeir give a proved $O(N^{1/5}\log^{16/5}N/(\log\log N)^{3/5})$ bit upper bound. [Article](https://doi.org/10.1090/mcom/3708) |
| Known high bits and small roots | N plus sufficiently many correct high bits of a balanced factor → both factors | Coppersmith gives polynomial time under the stated accuracy hypotheses. No such bits are supplied to blind search or regression here. [Coppersmith](https://doi.org/10.1007/s001459900030) |
| Partial key-bit reconstruction | Typical redundant RSA private-key representation with a small public exponent and randomly revealed bits | Heninger and Shacham report recovery around a 0.27 random fraction under their model and analyze the threshold heuristically. Product-only lifting here retains two branches per solution per additional bit. [Authors' paper](https://hovav.net/ucsd/papers/hs09.html) |
| Eigenform coefficients | Exact coefficient evaluator → factor recovery on a density-one subset under the form hypotheses | Bach and Charles give a conditional polynomial-time reduction. Computing the required coefficients carries its own cost. [Bach and Charles](https://arxiv.org/abs/0708.1192) |
| Arithmetic step model | N, with unbounded-register arithmetic → a nontrivial factor | Shamir gives O(log N) arithmetic steps using intermediates with exponentially many bits in the binary input length. [Shamir](https://doi.org/10.1016/0020-0190(79)90087-5) |
| Capped breadth-first search | N → first proper divisor | At most 4N popped vertices. Each edge costs O(b³) bits or less, with an indexed visited array. Measured slope 0.458801, log-space R² 0.226. [Per-input work](../../artifacts/pq-function-map/blind-work.csv) |
| Partial observations and learned predictors | N → candidate sum | Held-out tests score exact sums and absolute error. The fixed interval and depth-two model use a constant number of public features and root operations. Numerical scores cover only the specified finite ranges. [Scores](../../artifacts/pq-function-map/held-out-sums.csv) |

Earlier volumes catalogue additional midpoint inequalities, divisor sums, character and class-number approaches, geometric selectors and learned comparisons with their information requirements. [Series formula catalogue](../../sawtooth-search/FORMULAS.md) · [Volume III](../../papers/sawtooth-search-iii/)

## E · Comparing the methods themselves

Assigning the same first-occurrence integer code to equal outputs produces a canonical array for each function. Comparing full arrays identifies 57 partitions. One partition contains all 39 lossless rows. Composing any observable with a deterministic recoding merges or preserves its output cells. The chain rule gives $H(f)-H(g(f))=H(f\mid g(f))\ge0$. [Partition membership of all 100 functions](../../artifacts/pq-function-map/partition-classes.csv) · [Blind work by bit length](../../artifacts/pq-function-map/work-by-bit-length.csv)

The semiprime geniustree fits a depth-two regression to the labelled training sums. At each node the split with smallest total within-child squared error wins. Ties follow feature order and threshold order. Each leaf has at least 32 training samples. The fit chooses its features and leaves before evaluating the larger disjoint product band. The analytic-midpoint and training-mean predictors are scored with identical rounding rules. The tree reaches 548 exact sums with the public residue condition, and the projected training mean reaches 555. All six scores, including parity-only controls, are recorded. There is no asymptotic accuracy claim. [Frozen tree](../../artifacts/pq-function-map/geniustree.json) · [Scores](../../artifacts/pq-function-map/held-out-sums.csv)

## F · Recursive self-improvement

Reserved for a future comparison of successive training procedures.
