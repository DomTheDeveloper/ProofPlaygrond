"""Rebuild the 100-function study and its data from prime enumeration."""
import argparse
from pathlib import Path

from .complexity import write_costs
from .data import DEFAULT_OUTPUT, map_pairs
from .expressions import input_examples, work_by_bits
from .figures import draw, sum_geometry
from .grammar import write_grammar
from .hierarchy import evaluate_tree
from .measure import run_catalogue
from .report import make_report
from .residues import verify_residues
from .routes import run_routes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    out = parser.parse_args().output
    out.mkdir(parents=True, exist_ok=True)
    pairs = map_pairs()
    panel = run_catalogue(pairs, out)
    write_costs(panel, out)
    input_examples(out)
    verify_residues(pairs, out)
    write_grammar(out)
    routes = run_routes(out)
    report = make_report(pairs, panel, routes, out)
    work_by_bits(out)
    scores = evaluate_tree(pairs, out)
    draw(panel, report, out)
    sum_geometry(pairs, out/"figures")
    print(f"{len(pairs):,} pairs, {report['lossless']}/100 dataset-lossless; "
          f"blind-work slope {routes['work_exponent']:.6f}")
    print(f"Held-out sum prediction: {scores[-1]['exact_sums']} exact of {scores[-1]['test_pairs']}")


if __name__ == "__main__":
    main()
