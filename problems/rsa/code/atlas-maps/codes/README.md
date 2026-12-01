# RSA code bank

Structured data for the semiprime solver: the real challenges we never touch, the
matched look-alikes we study instead, and a large bank of known-factor codes for
testing. Six JSON files, three `*_codes` / `*_notes` pairs.

A "code" is a semiprime `N = p * q` written as a decimal string (the integers are
far larger than JSON numbers reproduce exactly, so every `N`, `p`, `q` is a string).

## Files

| File | What it holds |
| --- | --- |
| `challenge_codes.json` | The official RSA Factoring Challenge numbers, **unmodified**. Solved codes carry `p` and `q`; open codes carry only `N`. |
| `challenge_notes.json` | Public, `N`-only observations per challenge (parity, residues, sawtooth range, two-square status, witnesses, which deductions are singled out). A `verified` block is added only for solved codes. |
| `mirror_codes.json` | For each challenge, known-factor **look-alikes**: same bit length and same `N mod 4`, balanced factors we generated. Several per challenge, to probe different properties of a same-size key. |
| `mirror_notes.json` | The same observations as the challenge notes, but exact — the mirror's factors are known, so every deduction can be checked against the truth. |
| `test_codes.json` | A large bank of known-factor semiprimes: a graded balanced ladder plus one family per special structure (small factor, close factors, smooth p±1, medium factor). Every entry has `p` and `q`. |
| `test_notes.json` | Per-test-code prime properties (bit sizes, gap, p±1 roughness) and the default portfolio's measured solving method and time. |

## Rules

1. **`challenge_codes.json` is canonical and never edited by hand or by a tool.** It
   is the verified transcription of the public RSA numbers. Its integers are checked:
   digit and bit counts recomputed from `N`, every published `p*q` equals `N`, and
   `p, q` are confirmed prime (Baillie–PSW). An open code has **no** `p`/`q`: we do not
   invent factors we do not have.
2. **Open codes get only public observations.** Anything in `challenge_notes.json` for
   an open code is computable from `N` alone. A statement that needs the factors lives
   in a `verified` block, which exists only for solved codes and for mirrors.
3. **Mirrors stand in for the open challenges.** We cannot study RSA-2048's factors, so
   `mirror_codes.json` holds semiprimes of the *same bit length* (and matching
   `N mod 4`) whose factors we chose and therefore know. A mirror is a study aid, never
   a claim about the real code. Each challenge may have several mirrors so a test can
   match a different property each time.
4. **Everything in `mirror_*` and `test_*` is solved by construction.** We built the
   primes, so the notes can be as deep as we like, and any solver result can be scored
   against the known answer.
5. **A reported factorization is always verified.** The solver returns `factored` only
   after checking `p*q == N` by exact integer arithmetic. It never guesses; a spent
   budget is `unknown`.
6. **The derived files are reproducible.** `challenge_notes`, `mirror_*` and `test_*`
   are regenerated from `challenge_codes.json` by `build_codes.py` with a fixed seed.

## Regenerate

```bash
python build_codes.py            # rewrite the five derived files from challenge_codes.json
python build_codes.py --seed 7   # a different reproducible draw of mirrors and tests
python build_codes.py --no-mirrors   # skip the slower large-prime mirror generation
```

`challenge_codes.json` is the input and is not rewritten. The solver and its
measurements read these files through `factor_portfolio.py` and `geniustree.solve`
in the parent directory; see `../README.md`.

## Field notes

- `sawtooth` gives the interval the larger prime `p` occupies: `p ∈ (⌊√N⌋, N/3]`, with
  a balanced key putting `p` below `√(2N)`. Bit lengths are reported because the
  interval endpoints are themselves cryptographic-size integers.
- `two_square_status` is `true`/`false` when a bounded search or a congruence settles
  whether `N` is a sum of two squares, and `null` when the budget did not decide it
  (the full search is Θ(√N), out of reach for a challenge-size `N`).
- `possible_factor_sum_mod_8` and `factor_residue_pairs_mod_4` are the public residue
  deductions under the distinct-odd-prime promise; `singled_out_sum_mod_8` is true when
  the public data pins `(p+q) mod 8` to a single value.
- In `verified` blocks, `*_rough_bits` is the bit length of what survives after
  stripping every prime factor below 10^6 from `p−1`, `p+1` or `q−1`: small means
  smooth (a p±1 method would help), large means the method will not.
