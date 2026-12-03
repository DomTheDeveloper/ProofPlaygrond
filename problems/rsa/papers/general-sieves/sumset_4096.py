"""Replay a 4096-bit split under a public sparse binary support restriction.

Usage: python3 sumset_4096.py ./block_sieve

The solver receives N and two lists computed solely from its bit width under
the stated family promise. The lists do not depend on the hidden exponents.
The independent post-check certifies primality of the two returned factors.
"""
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile


N = int(
    "5874687457948982850141108997781012152012298900891533764661313343472240732340010694774650"
    "8171343612656675068502687208534636801005897950890408557029941639296884460080015596792534"
    "5512628429527677165017699394677524631819218976018567428074850953997353635814529255736182"
    "7996869590780846854657481784426268156613330805476076997761368271391012550308333815102873"
    "4073995874955326510862728717173387715502586954557027532684289256104670226359064451945149"
    "6513409290933399986569116755343902610691503534009683373040611146801123982757598191623999"
    "7927489760840539468952328359723303224112057302523590571048412290667353107479338479034356"
    "1760263953796881417923649721994973020367488541220185724870631846768234778238950681249838"
    "2182174333991420131583581505212744071043606769032952742798141073244334381226285111015432"
    "2714370312385151150825219293077341706801113678870583215289426880298020067997313914449364"
    "9614334745716619047816022120555822486837359488784597347011505612630116347454114672263512"
    "2610507628053684196511248069125432618457927241039364135245565335150681503327385745339517"
    "2568595355632226441557622180852521559680002115798428595407018805039374114221957965726083"
    "8308914910455669149978792367375461596598531495047798687606797840035469915334362741604352"
    "1"
)


def support(width):
    if width != 4096:
        raise ValueError("this fixture uses 4096-bit support bounds")
    half = width // 2
    start = 3 << (half - 2)
    a = [start + (1 << i) for i in range(half // 2 + 1, half // 2 + 129)]
    b = [(1 << j) + 1 for j in range(1200, 1328)]
    return a, b


def prove_proth_prime(n):
    # Let 2^v be the exact 2-part of n-1. For EACH prime s|n, a^((n-1)/2)
    # = -1 mod s forces 2^v | ord_s(a) | s-1. Here 2^v > sqrt(n).
    if n <= 2 or n % 2 == 0:
        return False
    two_part = (n - 1) & (1 - n)
    return two_part > math.isqrt(n) and any(
        pow(a, (n - 1) // 2, n) == n - 1 for a in (3, 17)
    )


def main(binary):
    a, b = support(N.bit_length())
    with tempfile.TemporaryDirectory() as tmp:
        paths = [Path(tmp) / name for name in ("a.csv", "b.csv")]
        for path, offsets in zip(paths, (a, b)):
            path.write_text(",".join(map(str, offsets)) + "\n")
        proc = subprocess.run([str(Path(binary).resolve()), "--sumset", str(N),
                               *map(str, paths)], text=True, capture_output=True, check=True)
    parsed = re.match(r"p=(\d+) q=(\d+) (.*)", proc.stdout.strip())
    if parsed is None:
        raise RuntimeError("sumset returned no verified split")
    p, q = map(int, parsed.group(1, 2))
    if p * q != N or p.bit_length() != 2048 or q.bit_length() != 2048:
        raise RuntimeError("incorrect product or factor widths")
    if not all(prove_proth_prime(x) for x in (p, q)):
        raise RuntimeError("primality certificate failed")
    print("Certified 4096-bit split;", parsed.group(3))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    main(sys.argv[1])
