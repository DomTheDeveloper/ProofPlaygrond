"""Order public sum filters by local density."""
from geniustree import FILTER_MODULI as F_MODS, FILTER_SQUARES as SQUARES


def compiled_order(n):
    nonresidues, residues, divisors=[],[],[]
    for ell in F_MODS:  # F_MODS is in descending order
        r=n%ell
        if r==0:
            divisors.append(ell)
        elif r in SQUARES[ell]:
            residues.append(ell)
        else:
            nonresidues.append(ell)
    return nonresidues[::-1]+residues+sorted(divisors)  # F_COMPILED
