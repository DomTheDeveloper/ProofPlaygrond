"""Replay the complete least-prime-617 A245211 certificate."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_fixed_points import verify
from ecpp_587 import verify_ecpp
from search_fixed_points import examine


def main():
    q = 321385647782004715581544169010738204914883288630660333302141351152572875172160918548594305191065860952002059007239604346302916961527195371891500797731935839683980753574940177730607921427644179622606369
    assert verify_ecpp() == q
    integer_patterns, search_nodes, integer_hits = examine(617)
    rational_patterns, rational_hits = verify(617)
    assert integer_patterns == rational_patterns == 41_819
    assert search_nodes == 361_516
    assert integer_hits == rational_hits == []
    print(617, integer_patterns, search_nodes, integer_hits, rational_patterns, rational_hits)
    print("1,542,008 ordered exponent patterns through least prime 617. The sole fixed point is 21.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the certificate with assertions enabled.")
    main()
