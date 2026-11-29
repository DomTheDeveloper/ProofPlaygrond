"""Score 192 identifiable held-out products independently of the historical summary."""
import json
import zipfile
from decimal import Decimal as D, localcontext
from io import TextIOWrapper
from pathlib import Path
from statistics import median

DATA = Path(__file__).resolve().parents[2] / "artifacts" / "factor-error"
BATCH = "data-1024-4.txt"
SIZES = (1,18,100,2048)


def score():
    with zipfile.ZipFile(DATA / "experimental-data.zip") as evidence:
        with TextIOWrapper(evidence.open(BATCH)) as rows:
            pairs = [tuple(int(v, 16) for v in row.split()) for row in rows][:192]
    assert len(pairs) == len({n for n,_ in pairs}) == 192
    with localcontext() as ctx:
        ctx.prec = 90
        values = {m: [] for m in SIZES}
        for n, p in pairs:
            q, remainder = divmod(n, p)
            assert remainder == 0 and p <= q and p.bit_length() == q.bit_length() == 1024
            lo, hi = D(n) / (1 << 1024), D(n).sqrt()
            for m in SIZES:
                r = ((hi/lo).ln()/m).exp()
                c = 2*lo*r/(1+r)
                best = abs(c/p-1)
                for _ in range(1,m):
                    c *= r
                    best = min(best, abs(c/p-1))
                assert best <= (r-1)/(r+1) + D('1e-80')
                values[m].append(100*best)
    return {"batch":BATCH, "one_based_rows":[1,192], "products":192,
            "percent": {str(m): {"median":f"{median(v):.8f}", "maximum":f"{max(v):.8f}"}
                        for m,v in values.items()}}


if __name__ == "__main__":
    print(json.dumps(score(),indent=2))
