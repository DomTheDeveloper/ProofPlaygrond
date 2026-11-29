# Divisor-sum fixed points

[Lean witness for 21](Witness.lean) · [Structural Lean reduction](https://github.com/DomTheDeveloper/open-math-agents/blob/3c789e162ce0afbca110affd0f615e9ae0195c27/reductions/OeisA245211.conjecture.R3.lean) · [Two-prime argument](notes/two-prime-height/README.md)

The local Lean example evaluates the proper-divisor sum at 21. The structural reduction treats restricted supports. The separate finite exclusion through least prime 647 uses the [Python verifiers](scripts/), their [recorded outputs](audit/), and [layer-by-layer notes](notes/).

From this directory, check the witness with `lean +leanprover/lean4:v4.33.1 Witness.lean`. Run the last complete layer with `python3 scripts/least-prime-647/verify_647.py`. The [partial 653 layer](notes/least-prime-653-partial/README.md) leaves five possible leading exponents. Replay it with `python3 scripts/least-prime-653-partial/verify_653.py`.
