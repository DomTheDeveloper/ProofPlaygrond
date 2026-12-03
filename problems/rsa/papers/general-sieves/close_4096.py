"""Check the certified 4096-bit N-only Fermat control. Requires Python 3.8+.

Usage: python3 close_4096.py ./block_sieve
       python3 close_4096.py --verify-only

The C++ solver receives only N. The midpoint and certificate data are used
to independently verify the returned split.
"""
import math
from pathlib import Path
import re
import subprocess
import sys


N = int(
    "5874687457948982850141108997781012152012298900891533764661313343472240732340010694774650"
    "8171343612656675068502687208534636801005897950890408557029941639296884460079930583687406"
    "6453394450590841551865789381668969752336679347161213419440688259943829972341954448647014"
    "5835400972774163167176268882375032738913162614041408755248286511913888393725350017682683"
    "0750466311460115935133534893096368054500563072879258862999531932404598286546311726829744"
    "6892387866895411616091367892851217110497827179650670929026327114856320426299611657281175"
    "3811458978838948453006711605549540964744841964092351293982234738257240928267210218375435"
    "3287760985271955223903589327625952891623311008977006401086313963560863412024398843264737"
    "0319407800225186203557185648013152780920440904335126775115115578198465440680746550010591"
    "1674080702952391541617399749114956508317375645949691123554914258821793293915673362755692"
    "8589757189488583226573760125307029329523731433351782165148791217899812940969755800629726"
    "2838236295770885002087831169411959630836413853268417807405352515676160149002777247267809"
    "7665385159566514271683555737656932169018936101883648260622347231784520726573681361263588"
    "9070240275595649009676918736837846084124845019368296497075076028431060688200542715484569"
    "7"
)
# (Pocklington base, known prime-power factors of the predecessor), smaller first.
ROWS = [(7, [(2, 1000), (34159, 1), (20789, 1)]),
        (3, [(2, 1000), (5903, 1), (3257, 1)])]


def pocklington(n, row):
    base, powers = row
    f = 1
    for prime, exponent in powers:
        if prime < 2 or any(prime % d == 0 for d in range(2, math.isqrt(prime) + 1)):
            return False
        f *= prime ** exponent
    return ((n - 1) % f == 0 and f * f > n and pow(base, n - 1, n) == 1
            and all(math.gcd(pow(base, (n - 1) // ell, n) - 1, n) == 1 for ell, _ in powers))


def main(mode):
    mid = math.isqrt(N)
    if mid * mid < N:
        mid += 1
    gap = math.isqrt(mid*mid - N)
    if gap*gap != mid*mid-N:
        raise RuntimeError("first Fermat checkpoint missed")
    expected = [mid-gap, mid+gap]
    if (N.bit_length() != 4096 or not all(p.bit_length() == 2048 for p in expected)
            or not all(pocklington(p, row) for p, row in zip(expected, ROWS))):
        raise RuntimeError("width or Pocklington certificate failed")
    if mode != "--verify-only":
        proc = subprocess.run([str(Path(mode).resolve()), str(N)], capture_output=True,
                              text=True, check=True)
        match = re.search(r"\bp=(\d+) q=(\d+)\b(.*)", proc.stdout.strip())
        if match is None or sorted(map(int, match.group(1, 2))) != expected:
            raise RuntimeError("solver returned an incorrect split")
        print("N-only C++ output verified;" + match.group(3))
    print("4096-bit N; two certified 2048-bit primes; first Fermat checkpoint succeeds.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    main(sys.argv[1])
