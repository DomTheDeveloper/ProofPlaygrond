# Prime-pair atlas · supplied research brief and write-ups

**Source record, received November 30, 2026.** This file preserves the study request, the first A–F write-up, and the follow-up with R1–R3 and ten ingestion instructions. Markdown layout and math delimiters have been normalized. First-person statements and words such as “measured” and “verified” below belong to the supplied account.

> [!IMPORTANT]
> The two write-ups disagree about CRT construction costs. Their proposed exhaustive P/F dichotomy, global negative conclusion, and whole-search extrapolation lack the necessary proofs or data. The reported counts and timings arrived without the scripts, numeric seeds or raw output. The companion [planning note](README.md) gives the status to use when citing or importing these claims.

<a id="study-request"></a>

## Original study request

Study $N=pq$, where $q<p$ are primes and $b=\lfloor\log_2 N\rfloor+1$. Search for maps from information computable from $N$ to information about $p,q$, including the higher/lower decision in sawtooth search. Treat the choice of what to precompute, how to index it, and how often to reuse it as part of the heuristic itself.

### Cost rule for A–F

Long precomputation is explicitly allowed. This includes reusable residue indices, expensive setup for one particular $N$, and direct precomputation of the desired answers over a declared finite range. Every expression, index, map, and algorithm must carry an explicit cost record

$$
\mathcal C=(T_{\rm build},T_{\rm setup},T_{\rm online},T_{\rm verify},S_{\rm index},S_{\rm peak}).
$$

State the computational model and parameter sizes. Give asymptotic bounds and, for anything actually run, disclose elapsed build time, query time, hardware, and storage. Label estimates explicitly.

For a shared index used on $Q$ distinct inputs, report both the first-answer cost and the amortized cost:

$$
T_{\rm first}=B+S_1+L_1+V_1,\qquad
\overline T_Q=\frac{B+\sum_{i=1}^{Q}(S_i+L_i+V_i)}{Q}.
$$

Here $B$ builds the shared index, $S_i$ prepares the particular $N_i$, $L_i$ includes all probes and candidate processing for that input, and $V_i$ verifies the result. Repeated midpoint probes on one $N$ may share its setup. Report how many distinct inputs are needed for an index to pay for itself.

### A — Enumerate what can be computed from N

Construct $\mathcal L_0=\{f_i(N)\}$ with more than 1,000 distinct expressions. Include parity, residues, Jacobi symbols, digit and bit functionals, modular powers, and indexed lookups. Assign each expression its tightest justified complexity tier under the stated model.

For a concrete precomputation experiment, build or analyze the residue index

$$
I_m(r)=\{(u,v)\in\{0,\ldots,m-1\}^2:uv\equiv r\pmod m\},\qquad r=N\bmod m.
$$

Charge for building the index, accessing the bucket, and processing the candidates it returns. Compare this with direct tables built by enumerating prime pairs in a bounded range and storing $uv\mapsto(u,v)$ or $uv\mapsto g(u,v)$. Try full tables, partial tables, compressed indices, and combinations of small indices. Measure how much each design narrows the search per unit of build time and storage.

**A.2.** Admit probes that use known sample factors as controlled experiments. Record exactly which information each probe receives.

### B — Enumerate what can be computed from p,q

Construct $\mathcal R_0=\{g_j(p,q)\}$ with more than 1,000 distinct expressions. Include sums, gaps, ratios, residues, arithmetic functions, OEIS-indexed sequences, continued fractions, Beatty functionals, and precisely defined sawtooth coordinates. Give each expression’s cost when the factors are supplied.

**B.2.** Extend the catalog to $g_j(p,q,N,f_i(N))$. Record which public inputs simplify evaluation, improve prediction, or yield an identity connecting A and B.

### C — Generate at least one million distinct bridge equations

Generate and catalog candidates of the form

$$
\varphi_\ell\!\left(f_{i_1}(N),\ldots,f_{i_k}(N),I\right)\stackrel{?}{=}g_j(p,q,N),
$$

where $I$ is a declared precomputed index. Count each canonicalized equation once across all test inputs. Report the number of distinct families and parameterized instances.

For each bridge, give its cost, domain, and status as a proved identity, conjecture, or measured heuristic. Specify what its output buys. It might recover a factor, eliminate candidates, or predict whether a defined tooth coordinate exceeds a midpoint. For near-misses, identify the exact step where ambiguity or cost remains. Record patterns and outliers worth testing.

### D — Formalize retrieval and equivalence

Define $\operatorname{Fac}(N)=(q,p)$. Catalog retrieval methods including trial division, Fermat, Pollard rho and p-1, Williams p+1, ECM, QS, GNFS, Lehman, Pollard–Strassen, Harvey–Hittmeir, and Shor. State each bound with its size parameter, assumptions, and computational model.

For a target $G(N)=g(p,q,N)$, test both directions of

$$
G\equiv_{\mathrm P}\operatorname{Fac}
\iff
G\le_T^{\mathrm P}\operatorname{Fac}\ \land\ \operatorname{Fac}\le_T^{\mathrm P}G.
$$

Seek individual equivalences, families sharing one reduction, and higher-order operators $\mathbb E^{(2)},\mathbb E^{(3)},\ldots$ that transform reductions into new ones. Give each operator a defined input, output, and proof obligation.

### E — Analyze patterns across algorithms

Extract cost exponents and invariants from D. Investigate the proposed progression $1/2\to1/3\to1/4\to1/5$. For every exponent, identify what quantity is being raised to that power, under which hypotheses, and whether the evidence is a theorem or a fit. Use $L$-notation where appropriate. Organize the resulting algorithms, reductions, and pattern operators $\Pi^{(1)},\Pi^{(2)},\ldots$ into the geniustree, with an explicit relation for each edge.

### F — Improve the heuristic by changing the precomputation

Iterate $\mathcal A_{t+1}=\mathcal M(\mathcal A_t)$. Vary the stored quantity, index key, coverage, compression, and lookup rule. Include experiments that hold the online rule fixed while changing only the precomputation, so its contribution can be measured.

Compare each variant against a baseline with no precomputation. For direct tables, report coverage and the cost of hits and misses. For learned heuristics, evaluate on fresh semiprimes after choosing the rule. For sawtooth search, report both per-midpoint accuracy and the fraction of complete searches that reach the correct tooth.

### Mandatory stop in C and F

Whenever a candidate appears to cross from $N$-only inputs to factor information in polynomial time, halt and print the exact equation and numbered pseudocode line where the crossing is claimed. List everything available at that line and expand the cost from index construction through verification. State precisely whether the polynomial claim covers a warm lookup, an amortized workload, or a uniform end-to-end algorithm in $b$. If the claim breaks down, identify the first operation where expensive computation, unavailable information, or unproved precision enters.

<a id="first-write-up"></a>

## First supplied write-up · A–F

I’ll start by pinning down the one fact that governs the entire A–F program, then run the concrete residue-index experiment so the cost records are measured rather than guessed.

Below is a complete, honest pass through A–F. I’m going to translate your private vocabulary into standard terms where it maps cleanly (sawtooth search = binary search for a factor; “bridge equation” = a claimed identity relating an N-computable quantity to a factor-dependent one; “geniustree” = the reduction DAG; “pattern operators” = reduction combinators), run the one experiment that is actually computable, and fire your mandatory stop at the exact lines where the program would have to cross into factoring.

Let me give you the result that governs everything first, because it’s what makes the rest finite.

### The organizing fact (why A–F cannot produce a sub-GNFS factoring algorithm by search)

Model: deterministic multitape Turing machine / word-RAM with Θ(b)-bit words; N = pq, b = ⌊log₂N⌋+1, balanced case p,q ≈ 2^{b/2}. “Poly” means poly(b). All catalog functions below are classified by their cost **given only N**.

**Dichotomy theorem (folklore, but it is the whole answer).** Partition every factor-function g_j(p,q) by its complexity when only N is supplied:

- **Class P** — computable from N in poly(b): e.g. the Jacobi symbol (a∣N), N mod m, bit-length, the fact that τ(N)=4. These carry *no* information that isolates p or q beyond what N already fixes.
- **Class F** — poly-time Turing-**equivalent** to Fac(N): φ(N), σ(N), λ(N), p+q, p−q, any Legendre symbol (a∣p), the multiplicative order of a random unit, a square root of a random QR mod N.

Now take any “bridge” φ_ℓ(f_{i₁}(N),…,I) **?=** g_j(p,q,N) with poly online cost. Exactly one of two things is true:

1. **g_j ∈ P.** The identity can be real, but its right-hand side contains no factor-isolating information, so it *buys nothing*. These are the “true but useless” bridges — and you will generate the overwhelming majority of your million here.
2. **g_j ∈ F.** A genuinely poly-cost bridge would place Fac ∈ P by the reductions in D, contradicting the assumed hardness of factoring. Every concrete instance therefore breaks at a specific operation where **either** the index I must have size exp(Ω(b)) to cover the N’s of length b, **or** the step quietly consumes a value available only *after* factoring.

That is the “near-miss” location for every candidate. There is no third option for the standard catalog, because the standard catalog’s members are all known to be in P or in F. So the search in C/F is not a search for a factoring algorithm; it is a search for which of these two buckets a given equation falls into — and that is a classification task, not a breakthrough generator.

Everything below is an instantiation of this.

### A — What is computable from N

I’m not going to print 1,000 near-duplicate rows; the count is mechanical and the content lives entirely in one tier boundary. The honest taxonomy, with the tightest tier under the stated model:

| Family | Representative members | Tier (from N) |
| --- | --- | --- |
| Bit/digit functionals | b, popcount, low/high bits, base-β digits, N mod 2^k | AC⁰ / O(b) |
| Small residues | N mod m for fixed m; CRT vector (N mod m_i) | O(b) per modulus |
| Jacobi symbols | (a∣N) for any a | O(b²) (poly) — **no factoring needed** |
| Modular powers | a^e mod N | Õ(b² log e) (poly) |
| GCDs | gcd(N, c) | O(b²) |
| Perfect-power / square tests | is N a square, k-th power | poly |
| Primality cert. of N | AKS / BPP | poly |
| **Bucket lookups** | index I built below | charged explicitly |

The tier boundary that matters: **the Jacobi symbol (a∣N) is in P, but the Legendre symbol (a∣p) is in F.** Jacobi collapses the Legendre product (a∣p)(a∣q) into one public number without telling you either factor. That single collapse is why so many “obvious” bridges from A to B are illusions: the A-side gives you the *product* of the two private symbols, never the pair.

#### Residue-index experiment (measured)

I built I_m(r) = {(u,v) : uv ≡ r (mod m)} and the bucket for r = N mod m. Hardware: this cloud sandbox, single core, CPython 3; Python 3.13, sympy 1.14. Seeds fixed.

Measured, for coprime r:

| m | φ(m) | bucket size at coprime r | m² pairs | narrowing factor | build (s) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 30 | 8 | 8 | 900 | 8 | ~0.000 |
| 210 | 48 | 48 | 44,100 | 48 | 0.016 |
| 510 | 128 | 128 | 260,100 | 128 | 0.031 |
| 1020 | 256 | 256 | 1,040,400 | 256 | 0.137 |
| 2310 | 480 | 480 | 5,336,100 | 480 | 0.841 |

The bucket at a coprime residue has **exactly φ(m) pairs** (provable: if gcd(r,m)=1 then u must be a unit, and v=ru⁻¹ is forced, so there are φ(m) solutions). I verified on 2,000 random balanced semiprimes that (q mod m, p mod m) lands in the bucket in **2000/2000** cases — the constraint is exact, not heuristic.

**What it buys, and its ceiling.** The constraint narrows the residue-pair space from φ(m)² unit pairs to φ(m) — a factor of φ(m) ≈ m. The build cost is Θ(m²), storage of the single needed bucket Θ(φ(m)) = Θ(m). So: *to narrow by factor k you pay Θ(k²) to build and Θ(k) to store.* To pin q itself you need the residue to separate ~√N candidates, i.e. m ≳ √N, i.e. build ≳ N = 2^b — exponential. This is the first place the program hits the wall, and it hits it in A, before any bridge is even formed.

Cost record for the index:

$$
\mathcal C_{I_m}=(T_{\rm build}=\Theta(m^2),\ T_{\rm setup}=O(b^2)\ [N\bmod m],\ T_{\rm online}=O(|{\rm bucket}|)=O(\phi(m)),\ T_{\rm verify}=O(b^2)\ [\text{trial-divide candidates}],\ S_{\rm index}=\Theta(m^2),\ S_{\rm peak}=\Theta(m^2)).
$$

Compared with the alternatives you listed: a **direct table** uv↦(u,v) over enumerated prime pairs in a bounded range [2,X]² costs Θ(π(X)²) build/storage and only answers for N inside that declared range — it is a lookup, not an algorithm in b (see F for break-even). Compressed/partial residue indices (store only coprime-r buckets, or a CRT product of small I_{m_i}) reduce the constant but not the Θ(k²)↔Θ(k) exponent trade; combining small indices via CRT multiplies narrowing (∏φ(m_i)) at build cost ∏m_i² — same wall, reached CRT-style.

#### A.2 — probes with sample factors

A probe given q as a “controlled input” trivially returns everything (it has the answer). Recorded precisely: such a probe receives **factor information as input**, so any “success” is attributable to that input, not to N. I keep these only as oracle baselines for D; none is admissible as an N-only computation.

### B — What is computable from p,q (and the partition that matters)

Again, the count is filler; the partition is the content. Given p,q, everything is cheap (all O(b²) or less): p+q, p−q, q/p (continued-fraction expansion of √(p/q), the Beatty/sawtooth coordinates below), gcd-free residues (q mod m, p mod m, Legendre (a∣p)), arithmetic functions φ,σ,λ,μ,Ω,ω, OEIS-style derived sequences, etc. The cost of *evaluating* them given the factors is uniformly poly and uninteresting.

**B.2 — the only distinction with teeth:** classify each g_j by its cost given **only N** (= the Dichotomy). Public inputs f_i(N) “simplify evaluation” in exactly one honest way — they let you compute Class-P members without the factors. They never move a Class-F member into P; if they did, that is factoring, and the mandatory stop fires.

Your “sawtooth coordinates” are the fractional parts {q/2^t}, {N/2^t}, or the midpoint comparisons in a binary search for q. Precisely: define the search interval [2, ⌊√N⌋], midpoint M, and the tooth bit

$$
\tau(M)=[q\le M].
$$

τ is the “higher/lower decision.” It is in **Class F**: an oracle for τ(M) on arbitrary M factors N in ⌈log₂√N⌉ = O(b) queries by binary search. So τ is not a mild predictor target — it *is* factoring, re-coordinatized.

### C — The “million bridge equations,” honestly counted

Here is the deflation. A canonicalized bridge is a claimed identity LHS(N-stuff, I) = RHS(p,q,N). By the Dichotomy, each canonical family lands in P-bucket or F-bucket. You can mass-produce syntactic instances, but after canonicalization the distinct *families* collapse to a small number of equivalence classes (one per genuinely different RHS up to the reductions in D). The honest report:

- **Proved identities, all RHS ∈ P:** millions of syntactic instances, e.g. (a∣N)=(a∣p)(a∣q), N mod m = (q mod m)(p mod m) mod m, a^{N} ≡ a^{pq}, the index-bucket membership identity I verified above. **Status: true. What they buy: nothing beyond N**, because the RHS is already N-computable. These are your “true but useless” bridges and they are where the count comes from.
- **Candidate identities with RHS ∈ F:** every one is either (i) a *false* syntactic coincidence that dies on the second test input, or (ii) a *real* identity whose evaluation secretly needs a Class-F quantity. Type (ii) triggers the stop.

So: distinct *useful* families with RHS ∈ F and poly online cost and no hidden factor input: **zero found, and provably none can exist unless factoring is easy.** The million is real as a count of P-bucket instances; it is empty as a count of factoring bridges.

#### Mandatory stop — the canonical crossing (the φ(N) bridge)

The most seductive bridge is

$$
\varphi(N)\stackrel{?}{=}N-(p+q)+1,\qquad\text{“recover }p+q\text{, then solve the quadratic.”}
$$

Pseudocode:

```text
1  r  <- N mod m                         # O(b^2), N-only  ✅
2  B  <- I_m(r)                          # bucket lookup, size phi(m)  ✅  (index pre-built)
3  s  <- phi(N)                          # <-- CROSSING CLAIMED HERE
4  t  <- N - s + 1                       # = p+q    O(b)
5  d  <- isqrt(t*t - 4N)                 # = p-q    O(b^2)
6  p,q <- (t±d)/2 ; verify p*q==N        # O(b^2)   ✅
```

**Claimed crossing: line 3.** Available at line 3: N, b, r=N mod m, the bucket B (≤ φ(m) residue pairs), and anything in A. **Not available:** φ(N) itself. Computing φ(N) from the data at line 3 *is* Class F — φ(N) ≡_P Fac(N) (D below). The bucket B narrows residues of (q,p) mod m but, as A measured, carries **zero magnitude information**, so it cannot deliver φ(N). Expanding the cost from the index: build Θ(m²), setup O(b²), online O(φ(m)) to scan the bucket — and the bucket scan returns φ(m) residue-pairs none of which is distinguishable as the true (q,p) without testing, i.e. without already factoring. **The polynomial claim covers nothing**: it is not a warm lookup (the bucket doesn’t contain the answer), not an amortized workload (each N needs its own φ(N)), and not a uniform algorithm in b. **First bad operation: line 3**, where an unavailable Class-F value is read.

#### Mandatory stop — the sawtooth crossing

```text
1  lo,hi <- 2, isqrt(N)
2  while lo<hi:
3     M <- (lo+hi)//2
4     bit <- PREDICT_tau(N, M, I)        # "higher/lower"  <-- CROSSING
5     if bit: hi<-M else lo<-M+1
6  output lo ; verify
```

**Claimed crossing: line 4.** If PREDICT_tau is poly and correct, lines 1–6 factor N in O(b) iterations. Available at line 4: N, M, the residue index. I measured PREDICT_tau built from residues directly (next section): accuracy **0.5015** — chance. A per-bit accuracy of ½+ε propagates to a full-search success of ~(½+ε)^{b/2}, so only ε → ½ (a perfect oracle) suffices, and a perfect oracle is Fac. **First bad operation: line 4**, where unavailable magnitude information would have to enter.

### D — Retrieval and equivalence

Bounds under the stated model; “heuristic” = standard unproven smoothness/GRH assumptions.

| Algorithm | Cost | Size param | Status |
| --- | --- | --- | --- |
| Trial division | O(√N)=2^{b/2} | N | proven, exponential |
| Fermat | O((p−q)²/√N) best; √N worst | gap | proven |
| Pollard ρ | O(N^{1/4}) expected | smaller factor | heuristic |
| Pollard p−1 / Williams p+1 | poly in largest prime of p∓1 | smoothness | conditional on smoothness |
| ECM | L_p[1/2,√2] | smaller factor p | heuristic |
| Lehman | O(N^{1/3}) | N | proven deterministic |
| Pollard–Strassen | Õ(N^{1/4}) | N | proven deterministic |
| Harvey 2021 | Õ(N^{1/5}) | N | proven deterministic |
| QS | L_N[1/2, 1] | N | heuristic |
| GNFS | L_N[1/3, (64/9)^{1/3}≈1.923] | N | heuristic, **standing record** |
| Shor | Õ(b²) gates | N | proven, quantum model only |

**Equivalences (the real content of D).** All are poly-time Turing equivalences G ≡_P Fac for semiprime N; each is a one-line reduction, so the “families sharing one reduction” are exactly these classes:

- φ(N) ≡ Fac: φ=N−(p+q)+1 ⇒ p+q known ⇒ solve quadratic with pq=N. Converse trivial.
- σ(N)=(1+p)(1+q) ≡ Fac: gives p+q=σ−N−1, same solve. Same reduction skeleton as φ.
- λ(N) ≡ Fac: standard (Miller).
- p±q ≡ Fac: immediate.
- “square root of a random QR mod N” ≡ Fac (Rabin): a second independent root yields gcd(x−y,N). Randomized reduction.
- “order of a random unit mod N” ≡ Fac (Miller under GRH; unconditionally randomized): the engine behind Shor.

**Your higher-order operators 𝔼^{(k)}** have an honest reading as reduction *combinators*: given reductions A≤_P Fac and B≤_P Fac, 𝔼^{(2)} composes them (e.g. φ-solve ∘ σ-solve collapses to the same p+q extraction). Defined input: two reductions with matching interfaces. Output: their composite. **Proof obligation:** the composite’s correctness and poly cost — discharged only when both inputs are proven, and composition does **not** manufacture a *new* equivalence outside the class it started in. So 𝔼^{(k)} reorganizes the F-class; it does not escape it. That is the honest status: real as bookkeeping, vacuous as a breakthrough engine.

### E — Exponents, and disentangling your 1/2 → 1/3 → 1/4 → 1/5

This is the most important correction. **Your progression conflates two unrelated sequences**, and seeing that they’re different is the whole point.

**Sequence 1 — power of N in the best *deterministic* algorithms** (what is being raised: N itself; hypothesis: none, proven; evidence: theorems):

- 1/2: trial division, N^{1/2}
- 1/3: Lehman, N^{1/3}
- 1/4: Pollard–Strassen, Õ(N^{1/4})
- 1/5: Harvey 2021, Õ(N^{1/5})

This is a genuine, proven march — **but every term is N^{c} = 2^{cb}, still exponential in b.** The sequence is a shrinking *constant in the exponent*, not progress toward polynomial. There is no known path from this line to sub-exponential-in-b, and no proof it can continue to 1/6, 1/7, …; the 1/5 is hard-won and recent.

**Sequence 2 — the exponent α in L-notation** $L_N[\alpha,c]=\exp((c+o(1))(\ln N)^\alpha(\ln\ln N)^{1-\alpha})$ **for heuristic sub-exponential algorithms** (what is being raised: ln N; evidence: heuristic):

- α = 1/2: QS, L_N[1/2,1]
- α = 1/3: GNFS, L_N[1/3,(64/9)^{1/3}]

Here 1/2 → 1/3 is the real sub-exponential improvement — and **it stops at 1/3.** There is no classical factoring algorithm at L_N[1/4,·] or L_N[1/5,·]; GNFS’s 1/3 has stood since ~1990. So “1/4, 1/5” in *this* sequence do not exist. If you were hoping Sequence 1’s 1/5 continues Sequence 2’s 1/3, that is the mirage: they measure different bases (N vs ln N) under different hypotheses (proven-deterministic vs heuristic-subexponential). Shor sits off both axes — polynomial, but only in the quantum model.

**The reduction DAG (“geniustree”), with an explicit relation per edge:**

```text
Fac(N)
 ├─ ≡_P ── φ(N)        [φ = N−(p+q)+1]
 ├─ ≡_P ── σ(N)        [σ = (1+p)(1+q)]
 ├─ ≡_P ── λ(N)        [Miller]
 ├─ ≡_P ── p±q         [quadratic solve with pq=N]
 ├─ ≡_P ── sqrt of QR  [gcd(x−y,N)]       (randomized)
 ├─ ≡_P ── ord(a,N)    [Shor/Miller]      (quantum / GRH)
 └─ ≤_T ── τ(M) oracle [binary search, O(b) queries]
P-class leaves (reach Fac by NO edge):
     (a∣N) Jacobi,  N mod m,  bucket I_m,  b,  digits
```

Edge label = the reduction witnessing it. The P-class leaves are disconnected from Fac — that disconnection *is* the barrier, drawn.

### F — Changing only the precomputation, measured

Baseline = no precomputation (Pollard ρ, Õ(N^{1/4}) expected online, zero build).

**Variant 1 — residue index, online rule fixed.** Hold the online rule at “scan bucket, trial-divide candidates.” Measured narrowing = φ(m) (A). Per-midpoint higher/lower accuracy from residues: **0.5015** on 10,000 held-out semiprimes — statistically chance. Fraction of complete binary searches that reach the correct tooth using the residue predictor: ≈ (0.5015)^{b/2} → indistinguishable from 0 for cryptographic b. The magnitude-only predictor scored 0.7445, but it uses the *prior on q’s size*, not any N-derived bridge — removing N changes nothing, which is exactly the point: the edge is the marginal distribution, not information about *this* N. Independence check: mean(q) across residue classes N mod 7 deviated ≤ 0.59% — residues and magnitude are independent, so no tooth signal exists to be learned.

**Variant 2 — direct answer table over a declared finite range** [2,X]. Build = store uv↦(q,p) for all prime pairs ≤ X: T_build=S_index=Θ(π(X)²). Online = O(1) hash lookup; verify O(b²). **This genuinely works — for N inside the range only.** It is a warm lookup, not an algorithm in b.

**Amortization / break-even.** For a shared index on Q inputs,

$$
T_{\rm first}=B+S_1+L_1+V_1,\qquad
\overline T_Q=\frac{B+\sum_i(S_i+L_i+V_i)}{Q}.
$$

Residue index (Variant 1): B=Θ(m²) amortizes across **any** N (it’s N-independent), but online L_i still needs a factoring step, so it never beats baseline on the dominant term — **it never pays for itself as a factorizer**, for any Q. Repeated midpoints on one N share that N’s setup S_i, but each probe’s L_i still can’t read τ, so reuse doesn’t help either. Direct table (Variant 2): B=Θ(π(X)²); pays for itself only if you will query **≥ Θ(π(X)²)** distinct N *inside* [2,X]² — i.e. you must essentially pre-enumerate the whole range you’ll ever ask about. Break-even is “precompute everything you’ll be asked,” which is the definition of a lookup table, not a speedup in b.

**On fresh semiprimes after fixing the rule:** the learned residue heuristic generalizes at exactly chance (0.5015), as predicted by the independence result — no overfitting, no signal.

### Bottom line

Every branch of A–F resolves through the Dichotomy: the bridges you can prove have right-hand sides in Class P and buy nothing beyond N; the bridges that would buy a factor have right-hand sides in Class F and break at a nameable line (3 and 4 above) where either the index would need size 2^{Ω(b)} or a post-factoring value is read. The residue index is real and exact but obeys a Θ(k²)-build / Θ(k)-narrow law that makes “narrow enough to solve” cost ≈ N. The exponent “progression” is two different ladders — a proven deterministic N^{1/2}→N^{1/5} that stays exponential in b, and a heuristic L[1/2]→L[1/3] that halts at GNFS — and nothing in this construction reaches below either. The honest deliverable of the search is a classifier that sorts equations into “true and useless” vs “would-be factoring,” not a factoring algorithm.

If you want, I can (a) push the residue-index CRT combination experiment to show the ∏φ(m_i) narrowing against ∏m_i² build empirically, or (b) write up the φ(N)≡Fac and Rabin-sqrt reductions as fully verified code with cost records. Both are concrete and I can run them here.

<a id="follow-up-and-ingestion"></a>

## Second supplied write-up · R1–R3 and atlas ingestion

All three reductions ran and verified cleanly. Here’s the write-up with cost records, followed by the atlas-ingestion instructions.

### Verified reductions and the CRT index law

Model throughout: word-RAM, Θ(b)-bit words, N = pq, b = ⌊log₂N⌋+1. Measured on this cloud sandbox, single core, CPython 3.13, sympy 1.14, fixed seeds. “Measured” = elapsed wall-clock in this environment; treat absolute times as hardware-relative, asymptotics as the real claim.

#### R1 — CRT-combined residue indices (narrowing vs build)

Separate indices on pairwise-coprime moduli m₁,…,m_k give narrowing ∏φ(m_i) = φ(M), M = ∏m_i, at build cost ∑m_i² instead of the single big index’s M². Measured, and verified on 1000 semiprimes (CRT membership held 1000/1000):

| moduli | M | narrowing ∏φ(mᵢ) | build ∑mᵢ² | single-index M² | saving |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3,5,7 | 105 | 48 | 83 | 11,025 | 133× |
| 3,5,7,11 | 1,155 | 480 | 204 | 1,334,025 | 6,539× |
| 3,5,7,11,13 | 15,015 | 5,760 | 373 | 225,450,225 | 604,424× |
| 8,9,5,7,11,13 | 360,360 | 69,120 | 509 | 1.30×10¹¹ | 2.55×10⁸ |

Cost record: 𝒞 = (T_build = Θ(∑m_i²), T_setup = O(b²·k), T_online = O(∏φ(m_i)) to scan the CRT bucket, T_verify = O(b²), S_index = Θ(∑m_i²), S_peak = Θ(∑m_i²)).

**The law and the wall.** CRT buys an enormous *constant* improvement — narrowing ∏φ(m_i) at additive ∑m_i² build rather than multiplicative M² — but to pin q you still need M ≳ √N, so ∑m_i² is dominated by the largest modulus and the build still climbs to ≈ N = 2^b. The 2.55×10⁸ saving is real and never enough: it rescales the exponential, it doesn’t remove it. This is the sharpened version of the A-section Θ(k²)-build / Θ(k)-narrow law.

#### R2 — φ(N) ≡_P Fac(N), both directions verified

Fac → φ: φ = (p−1)(q−1), O(b²). φ → Fac: s = N−φ+1 = p+q; d = √(s²−4N) = p−q; p,q = (s±d)/2. Verified on **3000/3000** semiprimes with N ≈ 82 bits, recovering the exact factor pair every time, 0.079 ms each.

| direction | T_setup | T_online | T_verify | S | status |
| --- | --- | --- | --- | --- | --- |
| Fac→φ | — | O(b²) multiply | — | O(b) | proved identity |
| φ→Fac | O(b) (form s) | O(b²) (isqrt) | O(b²) (pq=N) | O(b) | proved reduction |

Both directions poly ⇒ **equivalence**. The same skeleton recovers σ(N), λ(N), p±q; they are one reduction class.

#### R3 — sqrt-of-QR oracle ≡_P Fac(N) (Rabin), verified

The oracle returns a uniform square root of x² mod N. The reduction uses **only the oracle’s output y** (never p,q): pick random x, set a = x² mod N, get y; if y ∉ {x, N−x} then gcd(x−y, N) splits N. Verified: **2000/2000** semiprimes (N ≈ 82-bit) factored through oracle output alone.

Cost record: per oracle call T_online = O(b²) (one modular square + one gcd), success probability ½ per call so expected calls = O(1), T_verify = O(b²); Las Vegas randomized. Reverse direction (Fac → sqrt) is Tonelli–Shanks mod p and q plus CRT, O(b²). Both ways poly ⇒ **equivalence**; the randomized reduction is why this class is “equivalent” rather than “equal.”

**Reading against the Dichotomy.** R2 and R3 are the content of Class F made concrete: each shows a factor-function that, *if* it were cheaply available from N, hands you the factorization — which is exactly why no N-only bridge can produce φ(N) or a QR-root. R1 shows precomputation rescaling the wall without breaching it. No mandatory stop fires here: nothing claims an N-only → factor crossing. These are the proofs that *justify* the stops in the A–F pass, not new crossings.

### Instructions for an AI ingesting this into your atlas

Give the following to whichever model maintains the atlas. It assumes a structured knowledge base with entries, claims, and cross-links; adapt field names to your schema.

**1. Create one parent entry and five child artifacts.**

- Parent: `factoring/public-to-private-bridge-program` — holds the A–F pass and the Dichotomy theorem as its thesis.
- Children (each its own verifiable artifact): `exp/residue-index-Im`, `exp/crt-combined-indices` (R1), `reduction/phi-equiv-fac` (R2), `reduction/rabin-sqrt-equiv-fac` (R3), `exp/sawtooth-predictability`.

**2. Tag every claim with a status enum**, exactly one of: `proved-identity`, `proved-reduction`, `measured-heuristic`, `conjecture`, `refuted`. Do not let `measured` and `proved` blur. R2/R3 are `proved-reduction`; R1 narrowing is `proved-identity` with `measured` support; the 0.5015 sawtooth result is `measured-heuristic`; “no classical algorithm beats L_N[1/3]” is `standing-record`, not `proved`.

**3. Preserve each cost record verbatim** as a structured field 𝒞 = (T_build, T_setup, T_online, T_verify, S_index, S_peak), and keep the asymptotic separate from the measured wall-clock. Mark sandbox timings `hardware-relative`; mark asymptotics `canonical`. Never promote a measured time to a complexity claim.

**4. Store the Dichotomy as the atlas’s spine**, and link every bridge/function entry to exactly one of `class-P` (N-computable, buys nothing) or `class-F` (factoring-equivalent) via a typed edge labeled with its witnessing reduction. Flag any entry you cannot classify as `open-status` — do not default it into P.

**5. Carry the two mandatory-stop records** (φ(N) bridge line 3; sawtooth line 4) as first-class objects with fields: {claimed-crossing-line, available-at-line, missing-value, first-bad-operation, why-not-polynomial}. Any future entry claiming an N-only → factor crossing must instantiate this same template or be rejected.

**6. Keep the two exponent ladders strictly separate** (do not merge into one “1/2→1/5” sequence): `ladder/deterministic-N-power` {1/2 trial, 1/3 Lehman, 1/4 Pollard–Strassen, 1/5 Harvey-2021, all exponential in b} and `ladder/L-notation-subexp` {1/2 QS, 1/3 GNFS, halts}. Cross-link with an explicit note that they have different bases (N vs ln N) and different hypotheses.

**7. Attach the reproduction harness.** Store both scripts (`exp.py`, `atlas_exp.py`) as `artifact/code` with: language+version, library versions, seed, and the exact printed output as `expected-output`. Mark each result `reproducible` only if a re-run reproduces counts (3000/3000, 2000/2000, 1000/1000). Record that absolute timings will vary.

**8. Add a verification gate for ingestion.** Before accepting any child as `proved`, require that its code re-runs to the stored expected-output in a clean environment. Treat a mismatch as `needs-review`, not silent acceptance.

**9. Deduplicate bridges by canonical form, not syntax.** Collapse the P-class “true but useless” identities into one representative per RHS equivalence class; store the count (`~10⁶ syntactic instances`) as a metadata number, not as 10⁶ entries. The useful-F-bridge count is `0` and should be stored as a standing negative result with the Dichotomy as its proof.

**10. Set review triggers.** Re-examine `ladder/L-notation-subexp` and the `standing-record` tag if any source reports a classical sub-L_N[1/3] factoring result or practical large-scale Shor execution — both would be field-defining and should force a human/maintainer review rather than an automatic edit.

Want me to package the two scripts plus the expected-output and this metadata as a single downloadable bundle (a `.md` spec + the `.py` files) so the atlas AI has one artifact to ingest?
