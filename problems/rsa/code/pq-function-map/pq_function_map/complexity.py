"""Constructive bit bounds for the fixed catalogue, not claims of optimality."""
from .data import write_rows

# IDs refer to the published, ordered 100-function catalogue. For each row
# the bound describes evaluation from the inputs named in the catalogue.
COST_GROUPS = [
    ("O(1)", "fixed low bits or a constant on the promised inputs",
     (48, 49, 94, 95, 96)),
    ("O(b)", "copy, shifts, addition, linear bit scan, or a fixed modulus",
     (1, 2, 3, 5, 6, 26, 28, 32, 41, 50, *range(54, 66), 67, 68, 69, 70, 71, 82)),
    ("O(b^2)", "fixed-degree arithmetic, long division, or a base-conversion/bit loop",
     (4, *range(9, 21), 23, 24, 25, 27, 33, 34, 35, 40, 52, 53, 66,
      *range(72, 77), 78, 79, 80, 81, 83, 84, 85, 86, 87, 97, 98, 99, 100)),
    ("O(b^3)", "Euclidean reduction, integer-root bisection, or modular exponentiation",
     (7, 8, 21, 29, 30, 31, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 51, 77,
      *range(88, 94))),
    ("Theta(p+1)", "write p+1 ordinary binary digits", (22,)),
]


def cost_table(panel):
    indexed = {}
    for bound, reason, ids in COST_GROUPS:
        for number in ids:
            key = f"F{number:03}"
            if key in indexed:
                raise ValueError(f"duplicate complexity entry for {key}")
            indexed[key] = bound, reason
    if indexed.keys() != {row["id"] for row in panel}:
        raise ValueError("complexity table and catalogue disagree")

    for row in panel:
        key = row["id"]
        bound, reason = indexed[key]
        public = row["from_N_alone"]
        pair_bound = bound
        if public and key not in {"F094", "F095", "F096"} and bound in {"O(1)", "O(b)"}:
            # Uniform construction through N = p*q, even for rows with shortcuts.
            pair_bound = "O(b^2)"
        decoder = ""
        if row["inversion"] == "fast":
            decoder = "O(m)" if key in {"F022", "F026", "F070"} else "O(m^3)"
        elif row["inversion"] == "slow":
            decoder = "O(2^(m/2)*m^2) by trial division"
        yield dict(id=key, formula=row["formula"], inputs="N" if public else "p,q",
                   direct_bit_time=bound, construction=reason, from_pair_bit_time=pair_bound,
                   from_product_bit_time=bound if public else "O(sqrt(N)*b^2) by trial division, then evaluate",
                   inverse_bit_time=decoder or "no uniform exact bound claimed by this tag")


def write_costs(panel, out):
    write_rows(out / "complexity.csv", list(cost_table(panel)))
