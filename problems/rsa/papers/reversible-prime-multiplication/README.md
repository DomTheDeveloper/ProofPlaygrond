# Reversible Ordered-Prime Multiplication

By **Dom the Developer** · December 2, 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Reading page](index.html) · [Lean proofs](../../lean/reversible-prime-multiplication/) · [Code](../../code/reversible-prime-multiplication/) · [Verification records](../../artifacts/reversible-prime-multiplication/)

## Status

**Same-register existence is proved. The uniform compact-circuit conjecture remains open.**

For every factor-field width `k >= 2`, ordered prime multiplication extends to a permutation on exactly `2k` bits, mapping `p || q` to `p*q` whenever `2^k > p > q` are prime. Its inverse restores both factor fields. The canonical completion has cycles of length at most `k + ceil(log2 k) + 1`.

A refined completion uses reserved values already in the register space to make every cycle odd in length. It is therefore an even permutation without any global parity computation and has cycle length at most `k + ceil(log2 k) + 2`. Standard NCT synthesis gives finite circuits without added data wires.

The two-path statement concerns the two output readouts. It does not assert that a fully expanded gate-level dependency graph has only two paths.

## Further proved results

| Result | Exact scope |
| --- | --- |
| Eight-gate, six-wire circuit | Every ordered prime pair below 8; forward and inverse contracts proved in Lean |
| `2k-1` gates for `q=2` | Every odd `p < 2^k`, exactly `2k` wires |
| `9k-8` gates for `q=3` | Every odd `p < 2^k`, exactly `2k` wires; `9k+2` gates cover all p |
| Fixed-factor carry construction | Linear gate count for every fixed smaller factor; constants depend on that factor |
| Uniform known-factor compiler | Given k and an odd constant c, constructs an `O(k^5)`-gate circuit for all odd p; c is supplied during synthesis |
| Canonical closure equivalence | Polynomial-time tail-to-head evaluation is equivalent to deterministic polynomial-time distinct-semiprime factoring |
| Affine obstruction | For every `k >= 3`, NOT and CNOT alone cannot satisfy all prime-pair mappings |

The known-factor compiler is uniform in the bit length of the supplied constant. It is still a family `C_(k,c)`, whereas the conjecture requires one `C_k` generated from k alone and correct for every unknown q. No efficient unknown-factor recovery is claimed.

## The open conjecture

A deterministic algorithm, given k, constructs in polynomial time a polynomial-size circuit of NOT, CNOT and Toffoli gates on exactly `2k` wires, mapping every ordered prime pair `p || q` to `p*q`.

Such a circuit could be reversed in polynomial time and would imply deterministic polynomial-time factor recovery for promised products of two distinct primes. The paper does not prove the converse under the exact wire restriction. Efficient ordinary evaluation with an efficient inverse permits reversible simulation with clean padding; removing that padding remains a separate obligation.

## Evidence and formalization

- Canonical finite permutations: 87,376 states and 2,126 valid pair instances at widths 2 through 8.
- Local even completion: 21,840 states and 695 valid pair instances at widths 2 through 7.
- Four fixed-factor circuit families: 87,376 states checked per family at widths 2 through 8.
- Known odd-factor compiler: 790 odd-input cases across 31 constant rows at widths 2 through 7, plus independent small arithmetic-component checks.
- Lean: actual NCT semantics, gate-list reversal, conditional inverse correctness, gate-count preservation, and the full two- and three-bit prime-pair cases.

The conjecture is recorded as an unproved proposition. Its formal uniformity predicate is explicitly external; no generator function is treated as a proof of polynomial running time. All written results and the exact scope of Lean verification are identified in the paper.

Gate counts are upper bounds. Bounded eight-wire SMT searches timed out; no nonexistence or asymptotic conclusion follows. Full reproduction commands and optional synthesis dependencies are in the [code README](../../code/reversible-prime-multiplication/README.md).

## Related publication

This is a companion to [Reversible Prime-Pair Graphs, PR #293](https://github.com/DomTheDeveloper/math/pull/293), which publishes the finite graph theorem and a full-cost comparison. The shared existence argument is retained for a self-contained treatment. This follow-up adds the explicit small circuits, uniform supplied-factor constructions, local even completion, and compact-circuit conjecture analysis.

## References

- Shende, Prasad, Markov and Hayes, [Reversible Logic Circuit Synthesis](https://arxiv.org/abs/quant-ph/0207001).
- Eppstein, [The Complexity of Iterated Reversible Computation](https://theoretics.episciences.org/12313/pdf), Section 2 and Lemma 2.2.
- Agrawal, Kayal and Saxena, [PRIMES is in P](https://annals.math.princeton.edu/2004/160-2/p12).
