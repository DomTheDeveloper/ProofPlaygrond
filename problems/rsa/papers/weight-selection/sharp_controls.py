"""Certify five prime-product examples near the first-cell minimax crossing."""
from math import isqrt


def trial_prime(n):
    return n >= 2 and (n == 2 or (n % 2 == 1 and all(
        n % d for d in range(3, isqrt(n) + 1, 2))))


def proth_prime(n, witness):
    # Every prime divisor is 1 modulo the full power of 2 in n-1.
    twos = (n-1) & (1-n)
    return twos > isqrt(n) and pow(witness, (n-1)//2, n) == n-1


def check(K, q, p, expected_J, witnesses=None):
    if witnesses is None:
        prime = trial_prime(q) and trial_prime(p)
    else:
        wq, wp = witnesses
        prime = proth_prime(q, wq) and proth_prime(p, wp)
    if not prime or not K < q < p <= 2*q:
        raise ValueError("factor or width certificate failed")
    M = (isqrt(1 + 4*K)-1)//2
    if not (M*(M+1) <= K < (M+1)*(M+2) and M*p <= (M+1)*q):
        raise ValueError("uncertified first cell")
    # Directed rational sqrt bounds certify sqrt(p/q) below the crossing.
    scale = 1 << 512
    upper_z = isqrt((p*scale**2)//q) + 1
    upper_M = isqrt(M*scale**2) + 1
    lower_next = isqrt((M+1)*scale**2)
    if upper_z*(scale + upper_M) > scale*(scale + lower_next):
        raise ValueError("crossing certificate failed")
    n = p*q
    j1 = p+q - 1-isqrt(4*n-1)
    j2 = M*p+(M+1)*q - 1-isqrt(4*M*(M+1)*n-1)
    if not j1 == min(j1,j2) == expected_J:
        raise ValueError("offset failed")
    if 16*(K*j1)**2 >= n:
        raise ValueError("strict one-quarter upper bound failed")
    digits = isqrt((10**10*K*j1)**2 // n)
    print(f"N_bits={n.bit_length()} K=2^{K.bit_length()-1} J={j1} "
          f"KJ/sqrt(N)=0.{digits:010d} (truncated)")


if __name__ == "__main__":
    check(2**12, 268435459, 272217899, 13231)
    check(2**20, 68719476767, 68784614179, 15428)
    check(2**28, 70368744177679, 70373006109269, 64529)
    q = (85070591730234615865843651857942052897 << 128) + 1
    p60 = (85070591809460360676036520642549121370 << 128) + 1
    p100 = (85070591730234691423705125972586004460 << 128) + 1
    check(2**60, q, p60, 6276718637807066593805441660107540133344034005392609026981, (3,11))
    check(2**100, q, p100, 5708990430541495420997097599916869909439580715, (3,7))
