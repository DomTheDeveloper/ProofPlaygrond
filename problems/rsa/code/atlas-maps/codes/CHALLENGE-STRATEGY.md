# Getting the factors of the challenges: an honest plan

This records what it would actually take to recover `p` for the codes in
`challenge_codes.json`, what this solver can and cannot contribute, and the next
steps worth taking. It does not claim any new ability to factor a balanced RSA
modulus.

## Where the bounded portfolio stands

Every official RSA number is a **balanced** semiprime of **330 bits or more**, with
two prime factors of roughly equal size and no small, close, or smooth structure —
by construction, since RSA keys are generated to resist exactly the methods this
repository implements. So:

- The **challenge sweep abstains on all 54** (`bench_portfolio_ext.py challenges`): no
  split, and never a false factor.
- The **weakness screen finds nothing** (`screen_challenges.py`, which runs
  `weakness_scan` on every code): no small factor below 10^6, no Fermat-close pair,
  no `p±1` smooth to the probe bound, no small-`B1` ECM hit, no perfect power. That is
  the expected, honest result for well-generated keys, and it is the due-diligence
  check any real factoring attempt should run first.

The current pure-Python frontier, measured on **mirrors** (same bit length, known
factors, so we can score success), is balanced products up to roughly **96–128 bits**
via ECM and the quadratic-sieve backend, in seconds to minutes. RSA-100 is 330 bits —
about 200 bits beyond that frontier. Mirrors up to ~128 bits are the working study
range; larger mirrors exist for structural notes, not for factoring here.

## The three tiers and the realistic path for each

| Tier | Codes | Bits | Realistic route | Rough cost |
| --- | --- | --- | --- | --- |
| A | RSA-100 … RSA-129 | 330–426 | General number field sieve on one modern workstation; small ones also fall to an optimized MPQS | RSA-100 hours; RSA-129 days |
| B | RSA-130 … RSA-250 | 430–829 | GNFS on a cluster (done historically) | RSA-768 ≈ 2000 core-years (2009); RSA-250 ≈ 2700 core-years (2020) |
| C | RSA-260 … RSA-2048 | 862–2048 | A few recent ones are solved in the data; RSA-2048 and neighbours are open and beyond any classical computation | 2048-bit ≫ 10^9 core-years, or a fault-tolerant quantum computer running Shor |

The classroom quadratic sieve in `../../tooth-midpoint/` demonstrates the sieve
mathematics but is nowhere near fast enough for 330 bits; it is not a production
backend. Nothing in this repository implements the number field sieve.

## What this solver contributes toward the challenges

1. **A verified weakness audit.** `weakness_scan` / `solve(..., factor_strength="weak")`
   is a fast, exact screen for the structural flaws a secure key must not have. It is
   the right first pass on any modulus — including real keys one is entitled to audit —
   and it confirms the challenges carry none of those flaws.
2. **An opportunistic small/medium-factor catch.** The default and strong portfolios
   run ECM, so any challenge with an unexpectedly small or smooth factor would fall
   out immediately. None do.
3. **The research route the atlas is actually built for.** The missing-sum / split-CRT
   decoder turns a *narrowed factor-sum interval* `S = p + q` into verified factors:
   `D = S² − 4N`, and a square `D` with correct parity yields `p, q`. The decoder is
   implemented and verified. The open problem is the measurement: an **N-only
   observation that narrows the interval (or residue set) for `S` cheaply**. No such
   measurement in this repository narrows `S` enough to bite a balanced challenge —
   that is the honest state — but this is the one route here whose success would not
   require a small/smooth/close factor.

## Next steps, in priority order

1. **A scored S-narrowing evaluation (research, highest value).** This is now built
   and measured — see [`S-NARROWING.md`](S-NARROWING.md), `../sum_locator.py` and
   `../bench_s_narrowing.py`. The finding: free N-only narrowing of `S = p+q` beyond
   the `[2√N, 2.5√N]` interval is O(1) bits (a fixed forced-residue modulus, ~2–4
   bits, constant in N), while the interval is ~bits(N)/2 wide; the residue sieve pins
   `S` but only by screening ~2^(bits(N)/2) candidates (the quadratic-sieve wall). The
   true `S` is retained in 108/108 mirrors, so the narrowers are sound. The instrument
   now *scores* any new N-only observation by the bits of `S` it removes for its cost;
   the open problem is finding one that removes bits scaling with N at sub-screen cost.
   This is the route that could, in principle, reach a balanced challenge; it is open.
2. **An optional NFS backend for tiers A–B (engineering).** Integrate CADO-NFS behind
   an explicit `nfs` option / `factor_strength="strong"` extension, clearly separated
   from the atlas methods, and benchmark the combined program against CADO alone to see
   where the residue/geometry work saves real relations. This needs the external binary,
   compute, and network access, so it is a deployment step, not a pure-Python addition.
   It would make RSA-100-class codes genuinely reachable on one machine.
3. **Push the ECM/QS frontier (engineering, measured).** Extend the ECM schedule
   (larger `B1`/`B2`, Brent–Suyama stage two, more curves) and the QS backend, and keep
   measuring the per-second marginal gain (as in `portfolio-ext/`). This widens the
   mirror frontier (and catches any weak real key with a larger-but-still-findable
   factor) without claiming balanced-challenge reach.

## Bottom line

For a securely generated balanced modulus, recovering `p` needs either the number
field sieve at the scale its bit length demands, or a genuine mathematical advance
that narrows the factor sum from `N` alone. This solver provides the verified weakness
audit, the opportunistic factor catch, and the decoder that a future S-narrowing
observation would feed — and it abstains honestly everywhere else.
