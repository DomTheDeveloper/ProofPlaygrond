# Checks run for this archive

- Upper-word Lean project, Lean 4.35.0: all nine build jobs succeeded, including both numerical examples and the multiplier and gap specifications.
- All three upper-word Python reports matched the committed JSON after parsing. This includes both constructed semiprimes, four order witnesses, eight controls and 130,966 multiplier tests.
- The carry recurrence verifier checked 24 matched inputs, 14,066 rank witnesses, 1,688 disjoint rounded-score witnesses and the marked semiprime.
- The interval release verifier checked its public CLI, data, three lattice certificates, reflection and 34 recorded Lean axiom checks.
- The binary-carry arithmetic replay checked 2,047 nonzero binary polynomials, 8,190 residue payloads and eight prime pairs.
- The nested restoration and prime-product enumerations have their individual outputs alongside the witnesses.
