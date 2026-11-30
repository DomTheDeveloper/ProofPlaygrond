import argparse
from pathlib import Path

from .data import DEFAULT_OUTPUT, map_pairs
from .figures import draw
from .generator import run_generator
from .measure import run_catalogue
from .report import make_report
from .routes import run_routes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=10000, help="generated prefix (1 to 10000)")
    parser.add_argument("--output", type=Path, help="directory for tables and figures")
    args = parser.parse_args()
    if not 1 <= args.count <= 10000:
        parser.error("--count must be between 1 and 10000")
    if args.count != 10000 and args.output is None:
        parser.error("use --output for a smaller prefix to keep the published run intact")
    out = args.output or DEFAULT_OUTPUT
    out.mkdir(parents=True, exist_ok=True)
    pairs = map_pairs()
    panel = run_catalogue(pairs, out)
    routes = run_routes(out)
    generated = run_generator(pairs, out, args.count)
    report = make_report(pairs, panel, generated, routes, out)
    draw(panel, report, out)
    print(f"{len(pairs):,} pairs | {report['lossless']}/100 lossless | "
          f"{generated['lossless_by_prefix'][str(args.count)]}/{args.count} generated lossless")
    print(f"Work exponent {routes['work_exponent']:.6f} | full comparison in {out/'comparison.csv'}")


if __name__ == "__main__":
    main()
