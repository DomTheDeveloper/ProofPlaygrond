"""Bounded N-only factor-search portfolio for the atlas solve interface.

An unknown result is an honest work-budget outcome, never a primality result.
Only a proper pair checked by multiplication is returned as a factorization.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from math import isfinite, isqrt
from pathlib import Path
import resource
import sys
from time import perf_counter_ns

from power_fiber_search import EXTENDED_PRIMES
from sum_extraction import StreamingIndex, extract_sum


@dataclass(frozen=True)
class FactorPlan:
    window_bits: int = 24
    window_count: int = 4
    max_blocks: int = 16384
    max_squares: int = 10000
    direct_squares: int = 4
    multipliers: tuple[int, ...] = tuple(range(3, 64, 2))
    multiplier_half_sum_steps: int = 1 << 16
    blocks_per_multiplier: int = 256
    smoothness_seconds: float = 1.0
    dyadic_bits: int = 10
    triadic_power: int = 5

    def validate(self):
        integers = (self.window_bits, self.window_count, self.max_blocks,
                    self.max_squares, self.direct_squares,
                    self.multiplier_half_sum_steps, self.blocks_per_multiplier,
                    self.dyadic_bits, self.triadic_power)
        if any(type(x) is not int for x in integers):
            raise ValueError("search sizes and budgets must be integers")
        if not 0 <= self.window_bits <= 64 or self.window_count < 0:
            raise ValueError("window_bits must be 0..64 and window_count nonnegative")
        if min(self.max_blocks, self.max_squares, self.direct_squares,
               self.multiplier_half_sum_steps, self.blocks_per_multiplier) < 0:
            raise ValueError("work budgets must be nonnegative")
        if any(type(k) is not int or k < 1 or k % 2 == 0 for k in self.multipliers):
            raise ValueError("multipliers must be positive odd integers")
        if len(set(self.multipliers)) != len(self.multipliers):
            raise ValueError("multipliers must be distinct")
        if not isinstance(self.smoothness_seconds, (int, float)) or not isfinite(self.smoothness_seconds) or self.smoothness_seconds < 0:
            raise ValueError("smoothness_seconds must be finite and nonnegative")
        if self.dyadic_bits not in (0, *range(5, 17)) or self.triadic_power not in (0, *range(2, 9)):
            raise ValueError("unsupported local lift size")


def public_sum_windows(n: int, bits: int, count: int):
    """N-only heuristic windows; the chosen range assumes no actual ratio promise."""
    if count == 0:
        return []
    lower = isqrt(n - 1) + 1
    upper = isqrt(9*n // 8)
    if upper < lower:
        return []
    width = min(1 << bits, upper-lower+1)
    if count == 1 or width == upper-lower+1:
        return [(2*lower, 2*(lower+width-1))]
    starts = sorted({lower + (upper-lower-width+1)*j//(count-1) for j in range(count)})
    # Nearby small inputs may generate overlapping requested windows. Merge them
    # so the same candidate position is not knowingly charged twice.
    intervals = []
    for start in starts:
        end = start+width-1
        if intervals and start <= intervals[-1][1]+1:
            intervals[-1] = (intervals[-1][0], max(end, intervals[-1][1]))
        else:
            intervals.append((start,end))
    return [(2*a,2*b) for a,b in intervals]


def _validate_pair(n, pair):
    if pair is None or len(pair) != 2:
        raise ValueError("factor stage returned a malformed pair")
    q, p = sorted(map(int, pair))
    if not 1 < q <= p or q*p != n:
        raise ValueError("factor stage returned an invalid proper split")
    return q,p


def factor(n: int, *, plan=None, sum_windows=None, shared=None):
    """Run explicit finite budgets, returning immediately on an exact proper split.

    The sum and multiplier stages share max_blocks and max_squares. The direct
    preliminary tests consume the same square budget. The separate smoothness
    portfolio has a wall-time allowance in seconds and reports its own bounds.
    Preflight divisions/perfect-square detection remain available at zero search
    budgets, and their arithmetic and verification time are charged.
    """
    if type(n) is not int or n < 4:
        raise ValueError("expected integer N >= 4")
    plan = FactorPlan() if plan is None else plan
    if not isinstance(plan, FactorPlan):
        raise ValueError("plan must be a FactorPlan")
    plan.validate()
    if sum_windows is not None:
        sum_windows = list(sum_windows)
        if any(len(w) != 2 or any(type(x) is not int for x in w) or w[0] > w[1] for w in sum_windows):
            raise ValueError("sum windows must contain inclusive integer LOW <= HIGH")
    started = perf_counter_ns()
    build_ns = setup_ns = verify_ns = 0
    result = {"N": str(n), "bits": n.bit_length(), "status": "unknown", "pair": None,
              "method": None, "plan": asdict(plan), "attempts": [], "blocks": 0,
              "square_tests": 0, "direct_square_tests": 0,
              "small_division_tests": 0,
              "factor_labels_used": False, "index_serialized_bytes": 0,
              "index_python_graph_bytes": 0, "scope":
              "Proper factor search under finite public work budgets; misses do not certify primality or complete factoring."}

    def finish(pair=None, method=None):
        nonlocal verify_ns
        if pair is not None:
            tick = perf_counter_ns()
            result["pair"] = _validate_pair(n, pair)
            verify_ns += perf_counter_ns()-tick
            result.update(status="factor", method=method)
        total_ns = perf_counter_ns()-started
        online_ns = max(0, total_ns-build_ns-setup_ns-verify_ns)
        result.update(build_ns=build_ns, setup_ns=setup_ns, online_ns=online_ns,
                      verify_ns=verify_ns, total_ns=total_ns,
                      remaining_block_budget=plan.max_blocks-result["blocks"],
                      remaining_square_budget=plan.max_squares-result["square_tests"],
                      peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        result["costs"] = {
            "model": "Python arbitrary-precision arithmetic and fixed-width packed masks. Each phase retains its public bounds; no unit-cost assumption for N.",
            "T_build": {"ns":build_ns, "scope":"actual new shared-index construction and its automatic diagnostics; zero for caller-supplied indices"},
            "T_setup": {"ns":setup_ns, "scope":"public preflight, local row/layout selection, and component-specific setup"},
            "T_online": {"ns":online_ns, "scope":"remaining traversal, modular search and orchestration through final verification; output serialization excluded"},
            "T_verify": {"ns":verify_ns, "scope":"exact candidate square/product checks and final independent returned-pair verification"},
            "S_index": {"serialized_bytes":result["index_serialized_bytes"], "python_graph_bytes":result["index_python_graph_bytes"], "scope":"retained active index payloads; imported modules excluded"},
            "S_peak": {"process_rss_kib":result["peak_rss_kib"], "scope":"process high-water mark; child curve-process memory, when used, remains in its attempt record"},
            "bounds": {
                "parameters":"h processed packed blocks, w block width, j progression lanes, z exact tests, k local primes, b maximum bit length of N, multiplied targets and endpoints; A(b)=O(b^2 log(b+2)) is a conservative schoolbook arithmetic bound",
                "index":"fixed in b for the declared finite prime chart, lift exponents and block width; constructor cost and retained bytes are measured",
                "sum_and_multiplier_setup":"polynomial in b at a fixed chart/lane cap; explicit prefix enumeration and any higher local row construction are charged",
                "sum_and_multiplier_online":"O((1+h)*k*(w+A(b))+(1+h)*j*A(b)+(1+z)*(w+A(b))) conservative bit bound, including survivor extraction; h may grow exponentially with b for a complete search",
                "exact_verification":"O(z*A(b)), plus O(A(b)) for final independent pair verification",
                "working_storage":"index plus O(j*b+w) streaming bits, configured temporary higher-power rows and prefix-proposal workspace; those additional local sizes are fixed in b at the declared configuration. Retained attempt records add their explicitly reported output size",
                "smoothness_curves":"component-specific exponentiation/curve bounds and process memory are retained in the smoothness_curves attempt; no sum-window coverage follows from a miss",
            },
        }
        return result

    tick = perf_counter_ns()
    divisor = None
    for p in (2,)+EXTENDED_PRIMES:
        result["small_division_tests"] += 1
        if n % p == 0 and n//p > 1:
            divisor = p
            break
    root = isqrt(n)
    setup_ns += perf_counter_ns()-tick
    if divisor:
        return finish((divisor,n//divisor),"small_divisor")
    if root*root == n:
        return finish((root,root),"perfect_square")

    # A few exact Fermat probes avoid constructing an index for close inputs.
    if plan.max_blocks > 0:
        for a in range(root+1, root+1+min(plan.direct_squares, plan.max_squares)):
            tick = perf_counter_ns()
            d2 = a*a-n
            d = isqrt(d2)
            pair = (a-d,a+d) if d*d == d2 and a-d > 1 else None
            verify_ns += perf_counter_ns()-tick
            result["square_tests"] += 1
            result["direct_square_tests"] += 1
            if pair:
                return finish(pair,"direct_fermat")

    tick = perf_counter_ns()
    windows = public_sum_windows(n,plan.window_bits,plan.window_count) if sum_windows is None else sum_windows
    result["requested_sum_windows"] = [[str(a),str(b)] for a,b in windows]
    result["window_selection"] = "caller-supplied public intervals" if sum_windows is not None else "evenly spaced windows in a balanced search geometry; no balance promise inferred"
    setup_ns += perf_counter_ns()-tick
    can_screen = plan.max_blocks > 0 and result["square_tests"] < plan.max_squares
    if can_screen and (windows or plan.multipliers):
        if shared is None:
            tick = perf_counter_ns()
            shared = StreamingIndex(dyadic_bits=plan.dyadic_bits,triadic_power=plan.triadic_power)
            build_ns += perf_counter_ns()-tick
        result["index_serialized_bytes"] = shared.serialized_bytes
        result["index_python_graph_bytes"] = shared.python_graph_bytes
        result["shared_index_reused"] = build_ns == 0
        result["active_streaming_index"] = {
            "width":shared.width, "dyadic_bits":shared.dyadic_bits,
            "triadic_power":shared.triadic_power,
            "max_lanes":shared.base.max_lanes,
            "primes":list(shared.primes),
            "optimize":getattr(shared,"optimize",False),
            "prefix_min_blocks":getattr(shared,"prefix_min_blocks",None),
        }
        for low, high in windows:
            blocks_left = plan.max_blocks-result["blocks"]
            squares_left = plan.max_squares-result["square_tests"]
            if min(blocks_left,squares_left) <= 0:
                break
            attempt = extract_sum(n,low,high,shared=shared,max_blocks=blocks_left,
                                  max_squares=squares_left,direct_squares=0)
            result["attempts"].append({"stage":"sum_window","result":attempt})
            result["blocks"] += attempt["blocks"]
            result["square_tests"] += attempt["square_tests"]
            setup_ns += attempt["setup_ns"]
            verify_ns += attempt["verify_ns"]
            if attempt["pair"] is not None:
                return finish(attempt["pair"],"streaming_sum")

        blocks_left = plan.max_blocks-result["blocks"]
        squares_left = plan.max_squares-result["square_tests"]
        if plan.multipliers and min(blocks_left,squares_left) > 0 and plan.multiplier_half_sum_steps > 0:
            auxiliary = str(Path(__file__).resolve().parent.parent/"missing-sum-extraction")
            if auxiliary not in sys.path:
                sys.path.insert(0,auxiliary)
            from multiplier_search import search_multipliers
            attempt = search_multipliers(n,multipliers=plan.multipliers,
                         half_sum_steps=plan.multiplier_half_sum_steps,
                         max_blocks=blocks_left,blocks_per_multiplier=plan.blocks_per_multiplier,
                         max_squares=squares_left,shared=shared)
            result["attempts"].append({"stage":"multipliers","result":attempt})
            result["blocks"] += attempt["blocks"]
            result["square_tests"] += attempt["square_tests"]
            setup_ns += attempt["setup_ns"]
            verify_ns += attempt["verify_ns"]
            if attempt["pair"] is not None:
                return finish(attempt["pair"],"multiplier_sum")

    if plan.smoothness_seconds > 0:
        auxiliary = str(Path(__file__).resolve().parent.parent/"missing-sum-extraction")
        if auxiliary not in sys.path:
            sys.path.insert(0,auxiliary)
        from target_portfolio import factor_portfolio
        attempt = factor_portfolio(n,seconds=plan.smoothness_seconds)
        result["attempts"].append({"stage":"smoothness_curves","result":attempt})
        build_ns += attempt["build_ns"]
        setup_ns += attempt["setup_ns"]
        verify_ns += attempt["verify_ns"]
        result["index_serialized_bytes"] += attempt["index_serialized_bytes"]
        result["index_python_graph_bytes"] += attempt["index_python_graph_bytes"]
        if attempt["pair"] is not None:
            return finish(attempt["pair"],"smoothness_curves")
    return finish()
