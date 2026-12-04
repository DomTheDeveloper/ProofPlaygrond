"""Recover factors with ranked public divisor intervals and batched block products."""
import argparse
from contextlib import contextmanager
from dataclasses import asdict, dataclass
from json import dumps
from math import isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter


def center(n, rank):
    """Return the integer square-root anchor at this public rank."""
    if rank < 1:
        raise ValueError("the first rank is one")
    if rank == 1:
        return 1
    if rank == 2:
        return isqrt(n)
    if rank == 3:
        return isqrt(n // 2)
    index = rank - 3
    denominator = 1 << index.bit_length()
    numerator = 2 * index + 1
    return isqrt((denominator * n) // numerator)


def merge(intervals):
    merged = []
    for low, high in sorted(intervals):
        if merged and low <= merged[-1][1] + 1:
            merged[-1] = (merged[-1][0], max(high, merged[-1][1]))
        else:
            merged.append((low, high))
    return merged


@dataclass
class Stage:
    budget: int
    width: int
    centers: int
    raw_blocks: int
    merged_intervals: int
    covered_positions: int
    columns: int
    rectangle_cells: int
    column_gcds: int = 0
    leaf_gcds: int = 0
    backend_seconds: float = 0


def coverage(n, budget, uniform=False):
    """Return stage counts and column starts for row offsets 0 through width-1."""
    if n < 4 or budget < 1:
        raise ValueError("expected N >= 4 and a positive budget")
    upper = isqrt(n)
    count = 1 if uniform else budget
    intervals = []
    for rank in range(1, count + 1):
        anchor = center(n, rank)
        radius = budget * budget // rank
        intervals.append((max(1, anchor - radius), min(upper, anchor + radius)))

    joined = merge(intervals)
    positions = sum(high - low + 1 for low, high in joined)
    width = min(upper, 1 + isqrt(positions - 1))
    raw_blocks = sum((high - 1) // width - (low - 1) // width + 1
                     for low, high in intervals)
    blocks = merge(((low - 1) // width, (high - 1) // width) for low, high in joined)
    starts = []
    for first, last in blocks:
        for tile in range(first, last + 1):
            # A final partial tile shifts left, preserving full rows and bounds.
            start = min(1 + width * tile, upper + 1 - width)
            if not starts or start != starts[-1]:
                starts.append(start)
    stage = Stage(budget, width, count, raw_blocks, len(joined), positions,
                  len(starts), len(starts) * width)
    return stage, starts


@contextmanager
def open_engine(path=None):
    """Use an explicit binary, or compile the adjacent general-sieves source."""
    if path is not None:
        binary = Path(path).expanduser().resolve()
        if not binary.is_file():
            raise FileNotFoundError(binary)
        yield binary
        return
    source = Path(__file__).resolve().parent.parent / "general-sieves" / "block_sieve.cpp"
    binary = source.with_suffix("")
    if binary.is_file():
        yield binary
        return
    if not source.is_file():
        raise FileNotFoundError(f"{source} missing; supply --engine PATH")
    with TemporaryDirectory(prefix="rank-engine-") as folder:
        binary = Path(folder) / "block_sieve"
        subprocess.run(["c++", "-O3", "-std=c++17", str(source), "-lgmpxx", "-lgmp", "-o", str(binary)], check=True)
        yield binary


def evaluate(n, stage, starts, engine, folder):
    rows = folder / "rows.csv"
    columns = folder / "columns.csv"
    rows.write_text(",".join(map(str, range(stage.width))))
    columns.write_text(",".join(map(str, starts)))
    result = subprocess.run([str(engine), "--sumset", str(n), str(rows), str(columns)],
                            check=True, capture_output=True, text=True)
    fields = dict(token.split("=", 1) for token in result.stdout.split() if "=" in token)
    if int(fields["rows"]) != stage.width or int(fields["columns"]) != stage.columns:
        raise RuntimeError("backend evaluated a different rectangle")
    stage.column_gcds = int(fields["column_gcds"])
    stage.leaf_gcds = int(fields["leaf_gcds"])
    stage.backend_seconds = float(fields["seconds"])
    if result.stdout.startswith("no factor in sumset"):
        return None
    p, q = int(fields["p"]), int(fields["q"])
    if not (1 < q <= p < n and p * q == n):
        raise RuntimeError(f"invalid factors for {n}: {p}, {q}")
    return p, q


def search(n, engine, uniform=False):
    if n < 4:
        raise ValueError("expected N >= 4")
    upper = isqrt(n)
    stages = []
    budget = 1
    with TemporaryDirectory(prefix="rank-rect-") as folder:
        while True:
            stage, starts = coverage(n, budget, uniform)
            stages.append(stage)
            pair = evaluate(n, stage, starts, engine, Path(folder))
            if pair or stage.covered_positions == upper:
                return pair, stages
            budget *= 2


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--uniform", action="store_true", help="use only the unconditional center 1")
    parser.add_argument("--engine", type=Path, help="path to compiled block_sieve")
    args = parser.parse_args()
    with open_engine(args.engine) as backend:
        start_time = perf_counter()
        factors, history = search(args.n, backend, args.uniform)
        print(dumps({"n": args.n, "factors": factors, "uniform": args.uniform,
                     "elapsed_seconds": perf_counter() - start_time,
                     "stages": [asdict(stage) for stage in history]}, indent=2))
