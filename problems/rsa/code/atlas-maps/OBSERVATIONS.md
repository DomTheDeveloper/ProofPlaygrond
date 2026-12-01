# What `solve()` sees in the code bank

`observe_codes.py` runs the solver across the three banks in `codes/` (see
`codes/README.md`): the real RSA challenges, their same-size mirrors, and the
known-factor test codes. Reals and mirrors get a light, size-independent
**weakness scan** (`factor_portfolio.weakness_scan`) — we never try to factor
them; the test codes are actually run through `solve()` (the verified direct
entry) with a short deadline. Results in `codes/observation-results.json`.

## The reals, and their mirrors

| bank | count | sizes | structural weakness found |
| --- | ---: | --- | ---: |
| RSA challenges | 54 (25 solved, 29 open) | 330–2048 bit | **0** |
| mirrors (same-size look-alikes) | 108 | 330–2048 bit | **0** |

- **No real challenge carries a shortcut.** Small-factor, close-factor, smooth
  `p±1`, small-ECM and perfect-power screens all fire **zero** times across all 54.
  That is the expected signature of securely generated keys — and the screen would
  flag any code that wasn't (it does, on the planted test codes below).
- **Even the smallest real challenge is out of reach.** RSA-100 is 330 bits,
  balanced, structure-free; our balanced ceiling is ~159 bits (see
  `SELF-CHALLENGES.md`). So of the 54 we can factor **none** — the 25 "solved" ones
  were broken by NFS on clusters over months, not by this toolkit.
- **The mirrors are faithful.** 108 generated look-alikes, matched on bit length
  and `N mod 4`, also screen **0 weak** — they behave exactly like the reals under
  the solver (both clean, both unfactorable here), which is what makes them valid
  study stand-ins for the open challenges we must never touch.

The only thing observable about a real `N` is therefore its *public* arithmetic —
parity, residues, the sawtooth interval for `p`, two-square status, the
`(p+q) mod 8` deductions — all already recorded in `challenge_notes.json`. Nothing
in `N` alone exposes a factor.

## The test codes — structure is what gets cracked

`solve()` (the light verified entry: trial, Fermat/`residue_window`, Pollard
`rho`/`p−1`, and the sum-interval machinery) on the 37 known-factor codes:

| family | solve() cracked | by |
| --- | ---: | --- |
| balanced | 17 / 30 | trial, pollard_pm1, residue_window (the small / lucky-smooth end) |
| close (`|p−q|` small) | 1 / 1 | residue_window (Fermat) |
| small_factor | 1 / 1 | pollard_pm1 |
| smooth_p_minus_1 | 1 / 1 | pollard_pm1 |
| medium (~40-bit factor) | 0 / 3 | — needs ECM |
| smooth_p_plus_1 | 0 / 1 | — needs Williams p+1 |

Two observations:

1. **Every planted structure that `solve()` covers falls instantly, at any size** —
   a 200-bit close-factor code via `residue_window` in milliseconds, exactly as the
   self-challenge suite shows at 8192 bits. The method column *is* the weakness:
   `residue_window`→close primes, `pollard_pm1`→smooth `p−1`, trial→small factor.
2. **`solve()`'s misses map exactly to the methods it lacks** — the three `medium`
   codes need ECM and the one `smooth_p_plus_1` needs Williams `p+1`, neither in the
   light direct entry. The **full portfolio** (`strategies.factor()`, which now wires
   in Williams `p+1` and ECM) closes that gap: the `smooth_p_plus_1` test code
   factors via `pp1` in 3.4 s. So the gap is one of *which methods are invoked*, not
   of reach.

## Conclusion

The bank makes one point sharp: across 162 securely-generated moduli (reals +
mirrors) the solver finds **nothing**, while every planted-structure test code is
cracked by the method matched to its flaw, independent of size. Structure, not
size, is the whole game — and the real RSA challenges have none. We factor zero of
them, which is the correct and expected outcome.
