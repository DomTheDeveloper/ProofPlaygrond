"""Apply every admissible signed-digit width to each of the ordinary 2048-bit controls."""
import json
from pathlib import Path
from solver import block_search


def sweep():
    folder = Path(__file__).parent
    cases = [r for r in json.loads((folder/"results.json").read_text())
             if r["size"] == 2048 and r["family"] == "ordinary"]
    report = []
    for row in cases:
        n, hits = int(row["n"]), []
        for width in range(2, n.bit_length()+1):
            result = block_search(n,[width])
            if result is not None:
                g,_ = result
                assert n % g == 0 and 1 < g < n
                hits.append(dict(width=width, factor=str(g)))
        report.append(dict(index=row["index"],size=n.bit_length(),tested=n.bit_length()-1,hits=hits))
        (folder/"all_widths.json").write_text(json.dumps(report,indent=2)+"\n")
        print(row["index"], n.bit_length()-1, len(hits), flush=True)


if __name__ == "__main__":
    sweep()
