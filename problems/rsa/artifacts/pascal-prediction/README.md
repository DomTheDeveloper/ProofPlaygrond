# Pascal predictions on RSA-280

RSA-280 is the 280-decimal-digit, 928-bit public factoring challenge. No factor was obtained in this study. There are three different objects in the experiment: the public integer, replies generated from guesses made using that integer, and the unknown replies that a correct factor would generate. The machine-readable records preserve their provenance. [RSA-280 challenge status](https://qarena.ai/b/rsaladder/leaderboard?i=rsa-280) · [RSA-number catalogue](https://en.wikipedia.org/wiki/RSA_numbers#RSA-280) · [Exact integer used here](../../witness/pascal-prediction/rsa280.json)

| Rank | Result on this integer | Evidence |
| --- | --- | --- |
| 1 | The 97 wrong diagonal words cannot satisfy the decoder’s sufficient correlation condition on the 18-bit field. Their optimal possible agreement is at most 50.462532%, below the required strict 50.48828125% threshold. On the 17-bit field they also fall short of the 51% benchmark. | [Row bounds](../../lean/pascal-prediction/PascalPrediction/Coding.lean) · [Instance arithmetic](../../lean/pascal-prediction/PascalPrediction/Challenge.lean) |
| 2 | All 1,099,511,627,776 consecutive Fermat midpoints starting just above the square root fail. Two independent implementations give an empty set. The first 1,048,576 also have a separate compact Lean certificate. | [Trillion-midpoint witness](../../witness/pascal-prediction/trillion-midpoints.json) · [48 offsets and exact scan](../../witness/pascal-prediction/rsa280.json) · [Modular cover](../../witness/pascal-prediction/modular-sieve.json) · [Lean certificate](../../lean/pascal-prediction/PascalPrediction/Midpoints.lean) |
| 3 | The two-word decoder recovered exactly the two diagonal guesses used to produce its noisy replies. It received 2,480 bits, including one flip in every one of 155 rows. Its interpolation system had rank 155. Both decoded divisors have gcd 1 with RSA-280. | [Generator and independent decoder](../../code/pascal-prediction/fieldcode.py) · [Packed answers and both words](../../witness/pascal-prediction/rsa280.json) |
| 4 | RSA-280 is 5 modulo 8. Any odd factors have difference 4 modulo 8. The Pascal first bit takes both possible values on balanced products with this public residue. | [Arithmetic](../../lean/pascal-prediction/PascalPrediction/Arithmetic.lean) · [Explicit examples 77 and 221](../../lean/pascal-prediction/PascalPrediction/Paper.lean) |

## Which factor information was tested?

Write the smaller odd factor as $q$, the larger as $p$, and $W=p-(q-1)/2$. If $q<p<2q$, the half-row count of binomial coefficients nonzero modulo $pq$ equals $W$. We use $W$ as an arithmetic coordinate without assuming that RSA-280 satisfies strict balance. It obeys $q^2+(2W-1)q=2N$. At precision $k$, the odd root modulo $2^{k+1}$ is unique. For $k=463$, every possible smaller factor is strictly below $2^{464}$. Its full word therefore determines the integer $q$ uniquely. [Half-row proof and uniqueness](../../lean/projects/pascal-bounds/HalfRow.lean) · [Root lift](../../lean/projects/pascal-bounds/CountDecoder.lean)

Let $s=\lfloor\sqrt N\rfloor$, which is odd for this challenge. For $r=s-2j$ with $0\leq j<97$, define
\[
w_r \equiv Nr^{-1}-(r-1)/2 \pmod {2^{463}} .
\]
Here the inverse is modular. Multiplying the congruence by $2r$ verifies that $r$ is the odd root modulo $2^{464}$. The 97 roots are distinct and below $2^{464}$. The [word certificate](../../lean/pascal-prediction/PascalPrediction/Words.lean) constructs all 97 residues directly by nine modular Newton steps. Computing the product of the 97 candidates modulo $N$ and taking one gcd gives 1. The public integer thus certifies that every candidate full word differs from the true full word. Different long words can have the same 231-bit suffix.

Over $Q=2^{17}$ with the word written in 17-bit coefficient blocks, each polynomial has degree at most $d=27$. A polynomial distinct from the truth agrees at at most $d$ field inputs. The union of coincidence rows for $m$ wrong candidates therefore has size at most $md$. At any other row, a nonzero binary linear form vanishes on exactly half the masks, irrespective of the row sign. The total number of correct answers is at most $Q(Q+md)/2$. This proof allows the row selection and sign to depend on the row arbitrarily. Replacing $E$ individual answer bits can add at most $E$ correct answers.

For $m=97$ the ceiling is **50.9990692138671875%**. The 51% threshold is 8,761,733,284 correct answers, so at least 159,908 further favorable changes would be needed even at the ceiling. Under this bound, at least 98 distinct wrong full words would be necessary to have any chance of attaining 51%. With two guesses the ceiling is 50.020599365234375%. These are deterministic bounds for the specified predictor family. Agreement with the unknown true word was never measured. The full grid was handled symbolically.

| Target at 51% | Low bits | Field size | Degree | Full-grid questions | Conditional maximum list |
| --- | ---: | ---: | ---: | ---: | ---: |
| Short Pascal word under strict balance | 231 | 65,536 | 14 | 4,294,967,296 | 5,364 |
| Full arithmetic word $W$ | 463 | 131,072 | 27 | 17,179,869,184 | 5,153 |
| Whole smaller factor | 464 | 131,072 | 27 | 17,179,869,184 | 5,153 |

The list bound assumes 51% guaranteed per product. The 97-word exclusion concerns the full-length encodings. Generating accurate short labels from the public product remains open.

## A trillion consecutive midpoints

The prior [signed midpoint study](../signed-midpoints/rsa280-midpoints.txt) tested two windows of length $2^{34}$, including one starting at $a_0=\lfloor\sqrt{N}\rfloor+1$. The new run started at the same $a_0$ and increased the diagonal window to $2^{40}$, a factor of 64. Every midpoint in that contiguous range was excluded. The earlier separate off-diagonal window maps to 299,474,643,298 excluded integer rows of the larger-factor coordinate; that row count uses a different coordinate.

The eight starting moduli have product 2,793,510,720. By the Chinese remainder theorem they leave 933,120 admissible residue classes. The first implementation groups the remaining moduli and filters offsets in blocks. It reduces 367,271,275 offsets to nine after moduli through 137, one after 151, and zero after 163. The second implementation reverses the construction order of the initial classes. For each class it packs the 393 or 394 possible locations in an integer bit mask and intersects the permitted masks prime by prime. All 933,120 progressions empty. These calculations use the decimal challenge value alone. [Group counts](../../witness/pascal-prediction/trillion-groups.json) · [Progression counts](../../witness/pascal-prediction/trillion-midpoints.json) · [Independent Python replays](../../code/pascal-prediction/)

For the true prime factors $q<p$, the result implies
\[
p-q\ \geq\ 19293058682868470734614653077858018418994373093373207536606129220510274475482.
\]
This lower bound has 254 bits. Translating the result back to the factor axis gives a concrete sawtooth exclusion. The larger prime is at least $A+\text{gap}/2$, and the smaller prime is at most $\lfloor N/(A+\text{gap}/2)\rfloor$. There are **4,823,264,670,717,117,683,653,663,269,464,504,604,748,593,273,343,301,884,151,532,304,577,812,804,982** excluded odd integers immediately below the integer square root. They account for approximately $2.2796\times10^{-64}$ of all odd integers from one through that root. The [rounded coordinates](../../lean/pascal-prediction/PascalPrediction/Wide.lean) give both integer endpoints. Both endpoints are even, so each odd prime lies at least one integer farther out. The gap bound follows by taking the first odd unexcluded midpoint $A$ and rounding $2\sqrt{A^2-N}$ upward in units of two. The large computational coverage is represented by a precise [Lean proposition and a proved-form implication](../../lean/pascal-prediction/PascalPrediction/Wide.lean). The large enumeration has separate computational evidence. The next subsection details the smaller certificate.

## Independent checks of the first million midpoints

For $a=(p+q)/2$ and $h=(p-q)/2$, a valid factorization satisfies $a^2-N=h^2$. The searched integer midpoints started at $a_0=\lfloor\sqrt N\rfloor+1$ and ended at $a_0+2^{20}-1$, inclusive. The moduli 64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 and 41 leave 48 candidates. Each had a positive nonsquare difference. Continuing with 43, 47, 53, 59, 61 and 67 leaves 16, 6, 4, 1, 1 and 0 candidates, respectively. The witness stores the bit mask for every modulus. [Modular replay](../../code/pascal-prediction/modular_certificate.py)

Both primes have the same residue modulo four, so their midpoint is odd. Let $A$ be the first odd midpoint after the interval. Then $p-q\geq2\lceil\sqrt{A^2-N}\rceil$, giving the explicit lower bound
\[
18840890250637729685551573706582886180488396214722331099764035044708787876 .
\]
It has 244 bits and applies to the smaller certificate. The longer interval above gives the stronger 254-bit bound. [Start, endpoint and bound](../../witness/pascal-prediction/rsa280.json)

## The whole decoding threshold for the 97-word family

At fixed field size the sufficient correlation condition is $(2a-1)^2Q>d$ for agreement $a>1/2$. Combining it with the menu bound gives a general obstruction: **if $m^2d\le Q$, no row-wise mixture of $m$ wrong words can reach any agreement for which this theorem guarantees recovery.** Indeed $2a-1\le md/Q$, so $(2a-1)^2Q\le m^2d^2/Q\le d$.

The 17-bit field has degree 27. Its sufficient threshold is about 50.717624%, so missing the selected 51% benchmark alone does not settle every lower accuracy in that setting. Repack the same 463-bit words into 18-bit coefficients. Now $Q=262{,}144$, $d=25$, and $97^2\cdot25=235{,}225\le262{,}144$. The maximum agreement is **50.46253204345703125%**. The decoding theorem requires **strictly more than 50.48828125%**. At most 34,677,587,968 answers can be right; 34,695,282,689 are needed, leaving at least **17,694,721**. These are symbolic counts across a 68,719,476,736-entry grid. A decoder can still recover planted words from a structured table below its general sufficient threshold. [General theorem and arithmetic](../../lean/pascal-prediction/PascalPrediction/Threshold.lean) · [Exact Python calculation](../../code/pascal-prediction/thresholds.py) · [Numbers](../../witness/pascal-prediction/thresholds.json)

## What the sparse run measures

The field is defined by $X^9+X^4+1$. Two 463-bit guessed words have degree at most 51. Each of 155 rows was assigned one of the two evaluations and given a public row sign. Sixteen binary masks represent four linear and five quadratic monomials in four binary variables. The generator flipped exactly one reply per row. The decoder accepts only those replies, the degree and the public row order. A radius-one table recovers the row symbols. The decoder solves $vS(x)+T(x)=v^2$, extracts both roots of $Y^2+SY+T$, checks the complete polynomial products, and returns the two count words. A separate routine lifts and tests each proposed divisor. The true factors or their bits were never used. [Portable Python replay](../../code/pascal-prediction/rsa280.py)

The previous 2,048-bit controls used known factors to generate labels. Four factorizations were recovered there using 3,056 replies per product and 191 deliberate errors. Those controls demonstrated factor recovery under supplied information. The public challenge run demonstrates error correction when the supplied information encodes guesses. [Prior one-bit paper](../../pascal/sources/one-bit.pdf) · [Prior raw controls](../../pascal/data/assisted-575.json)

## How the other techniques apply to this same integer

| Technique | What the public RSA-280 evidence establishes |
| --- | --- |
| Factorial blocks and the small-factor sixth-root estimate | The [completed small-divisor run](../../experiments/rsa-280/) rules out every prime through 8,590,065,663. The [sixth-root time bound](../../small-factor-sixth-root/paper.pdf) assumes a prime factor at most $N^{1/3}$ and still grows exponentially in the binary input length. The RSA-280 run establishes only its reported finite cutoff. |
| Special-form tests | An [earlier run](../signed-midpoints/rsa280-special-forms.json) found zero square hits in 268,435,456 multiplied-Fermat trials, a gcd of 1 at stage one of the base-2 Pollard $p-1$ test with bound 1,000,000, and no divisor in 64 ECM curves with bounds 5,000 and 50,000. These are bounded experiments. |
| Sawtooth and signed midpoints | The [earlier signed-measurement study](../signed-midpoints/README.md) records two finite windows. The trillion consecutive midpoints above extend its diagonal window and give explicit bounds in both factor coordinates. The [geometric claim register](../../lean/TOOTH-FORMULAS.md) gives the precise remaining decision problem for a general midpoint. |
| Factor bits, carries and the regulator | The [carry and prefix studies](../sawtooth/README.md) report measurements on labeled cohorts. For this public RSA-280 input the complete words and the qualifying prediction accuracy are unknown. The [regulator archive](../sawtooth-regulator/README.md) documents the interval precision and independent unit information used on its own inputs. Its control factorizations do not determine an RSA-280 factor. |

## Proof and source inventory

The manuscripts and selected historical data are available in this folder through the `manuscripts` and `historical-data` directory links. These links refer to the canonical repository copies. The [claim register](claims.md) identifies Lean declarations and verification status for every section of the one-bit paper, the associated earlier reductions, and this RSA-280 experiment. The [earlier sawtooth research](../sawtooth/README.md) contains the separate diagonal, carry, midpoint, prefix and residue studies. The [factoring study](../../lean/FACTORING-STUDY.md) covers the additional bounded searches. The prior [RSA-280 small-divisor experiment](../../experiments/rsa-280/) used a different test. The reported small-prime cutoff there is 8,590,065,663. The [sixth-root paper](../../small-factor-sixth-root/paper.pdf) derives a fast factorial-block bound when the smaller prime is at most the cube root of the product. Whether RSA-280 meets that size hypothesis is unknown.

Lean 4.35.0 checked all 11 new modules, including 71 theorem or lemma declarations. The [compiler receipts](lean-audit.json) include the exact source hashes and printed theorem dependencies. The [verification notes](verification.md) describe the scope of the finite calculations and the kernel proofs. The complete original 55-member ZIP is identified in the claim register. Its original Python sources and data have not all been imported into this repository.

From the RSA directory, run the following commands with Python 3.10 or later.

~~~sh
python code/pascal-prediction/rsa280.py --check
python code/pascal-prediction/modular_certificate.py
python code/pascal-prediction/grid_census.py
python code/pascal-prediction/trillion_midpoints.py
~~~

The second large replay uses NumPy. Run `python code/pascal-prediction/trillion_grouped.py` to compare every grouped survivor count with the alternative witness.
