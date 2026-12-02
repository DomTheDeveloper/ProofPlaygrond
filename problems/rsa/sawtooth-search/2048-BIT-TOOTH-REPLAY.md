# Sawtooth Binary Search at the 2048-Bit Scale: A Certified Geometry Replay

Date: 2026-12-01

[Typeset PDF](../papers/sawtooth-2048-replay/paper.pdf) · [LaTeX source](../papers/sawtooth-2048-replay/paper.tex)

## Abstract

This note demonstrates the outer tooth-search geometry of Sawtooth Binary Search on a synthetic, balanced 2048-bit semiprime with disclosed factors. A known-factor direction oracle is used strictly as a training and verification fixture. The experiment reaches the correct tooth in 1,022 comparisons, including six initial cuts on probable-prime teeth. This confirms the interval-contraction architecture at full integer width; it does not establish efficient public-input factor recovery.

## 1. Tooth model and invariant

For a product N = pq of distinct odd primes p > q, the tooth label is p, consistent with the [comparator subseries](README.md). A cut R asks whether p > R, p < R, or p = R. If a certified direction is supplied, the surviving interval still contains p. For a numerical midpoint, updating the appropriate integer endpoint reduces the remaining interval size by approximately half. Snapping a cut to a prime tooth can slightly change that reduction.

The number of midpoint comparisons is logarithmic in the initial interval width, not a measurement of the computational cost of obtaining those comparisons. The exact direction oracle in the [repository implementation](code/sawtooth_search.py) can exhaust its work budget on a balanced modulus.

## 2. Disclosed synthetic fixture

Using SymPy 1.14.0, let B = 2^1024. The fixture uses the first probable primes strictly greater than floor(873201 B / 1000000) + 123456789 and floor(742019 B / 1000000) + 987654321, respectively. The values are:

```text
p = 156974744305490911294513702190216718641995111598940104161816420297013330246039246508444175106403582861178104560017580551301012884918517409177376869281819444880791302306485966608752374458027690631200551486843579122355242013972120930565902402037360884318274829280291440209420175100726426757098537982384325598013
q = 133392246223740078753739130836408134381447765993779138079373315390579642368522019162769211634295517470855525781028291427856617525465904607805520157635671950296666954511225262519236496686297025512422457159023163895587515731161071964848391532370394085692712182587666040433707415484024780612797626268352424824437
N = 20939213743306684443420549870341830758108033587578297602653539784929083181972065624349092369649394034251216264040693710493229127741137950099667867645308566215277873181071623126872452338895882922002943671875989786555161576047928134695663009064853658636943204459726866806136215158812571573669204831494880417241876456683401450342770172207254934419670165288757127438211562095017959018577629457929952753048485648366846868964632224851428885774289060753123427077626099269179668938805765608971973545235741392788547655572642412516912127154996891157425966232960227010607808764957162328748843741000278984347149553024376561043681
SHA-256(decimal N, no newline) = e92cea165d76deb3785f8351d4f8ee304cfebfffcb6b4da80bdf6e568b3468f6
```

Both factors have 1,024 bits; N has 2,048 bits. Exact multiplication and SymPy probable-primality checks passed. These factors are public by construction and must never be used as cryptographic keys.

## 3. Measured tooth-jump replay

The initial interval is [floor(sqrt(N))+1, B-1]. The upper endpoint uses the explicitly supplied 1024-bit larger-factor bound. The first six numerical midpoints are snapped down to probable-prime cuts; subsequent cuts use the ordinary integer midpoint. Direction labels are supplied by comparison to the disclosed p, not inferred from N. After each nonterminal direction the interval invariant is checked.

The first ten comparisons are shown below, with coordinates divided by B and rounded for display.

| Jump | R/B | Direction | Cut type |
|---:|---:|---|---|
| 1 | 0.902471033994684 | LOWER | Probable-prime tooth |
| 2 | 0.853706550992026 | HIGHER | Probable-prime tooth |
| 3 | 0.878088792493355 | LOWER | Probable-prime tooth |
| 4 | 0.865897671742690 | HIGHER | Probable-prime tooth |
| 5 | 0.871993232118023 | HIGHER | Probable-prime tooth |
| 6 | 0.875041012305689 | LOWER | Probable-prime tooth |
| 7 | 0.873517122211856 | LOWER | Numerical cut |
| 8 | 0.872755177164939 | HIGHER | Numerical cut |
| 9 | 0.873136149688397 | HIGHER | Numerical cut |
| 10 | 0.873326635950127 | LOWER | Numerical cut |

The exact final cuts are expressed as offsets from the known target.

| Jump | R - p | Direction |
|---:|---:|---|
| 1018 | -2 | HIGHER |
| 1019 | +4 | LOWER |
| 1020 | +1 | LOWER |
| 1021 | -1 | HIGHER |
| 1022 | 0 | FOUND |

All 1,021 nonterminal interval checks passed. The terminal cut equals the disclosed p exactly. This experiment was run with standalone Python integer arithmetic and SymPy 1.14.0, not the production solver. It is an oracle-assisted replay, not a timing benchmark of factor discovery.

## 4. What the result establishes

| Claim | Status |
|---|---|
| Full-width integer arithmetic | Verified on this fixture |
| Initial probable-prime tooth jumps | Six verified |
| Interval preservation | 1,021/1,021 checks |
| Terminal target equality | Verified |
| Independent factor discovery from N alone | Not tested by this replay |
| Efficient unrestricted HiLo | Not established |
| Improvement over GNFS | Not established |

A small-factor 2048-bit modulus and a deliberately close-prime 2048-bit modulus are also structured classes, not evidence of unrestricted factoring. Prior conversational claims about their recovery traces and a separate 1,020-comparison replay are not included as measured results because their original logs were unavailable for verification. The newly recorded fixture above supersedes those replay figures.

## 5. Conclusion

The outer Sawtooth Binary Search geometry scales to 2048-bit arithmetic when correct direction labels are supplied. This is a useful test of the representation, but the oracle must not be counted as a free public-input computation. Independent factor discovery and end-to-end speed require separate evidence.
