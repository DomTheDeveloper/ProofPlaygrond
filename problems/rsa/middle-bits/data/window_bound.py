from fractions import Fraction
from math import isqrt


def middle_tv_squared(high_bits, label_bits, low_index, window_bits):
    """Square of a conservative finite TV bound, for the strict 2048-bit prime-pair law."""
    X = 1 << 1023
    prime_lower = X // 1024
    top_bins = 1 << (high_bits-1)
    label_bins = 1 << (label_bits-1)
    K = 1 << window_bits
    M = K << low_index
    fourier_norm = low_index + 3
    scale = Fraction(16 * fourier_norm * 1024 * top_bins, prime_lower)
    val = Fraction(M + 2*X) + Fraction(window_bits*X*X,2*M)
    return scale**2 * (2*label_bins*K) * val


def power_certificate(h,t,k,b):
    sq=middle_tv_squared(h,t,k,b)
    n=(sq.denominator.bit_length()-sq.numerator.bit_length())//2
    while sq*Fraction(2)**(2*n)>=1:
        n-=1
    while sq*Fraction(2)**(2*(n+1))<1:
        n+=1
    return n

def high_only_cap(high_bits,target_bits=10):
    """The finite leading-bit bound, using rational enclosures of all constants."""
    Q=Fraction
    e=Q(16119,10**16)
    z=Q(1,3)
    lower=2*sum(z**(2*j+1)/(2*j+1) for j in range(20))
    upper=lower+2*z**41/(41*(1-z*z))
    assert 709<1023*lower and 1024*upper<710
    assert Q(1,710)-4*e/709>Q(1,1024)
    assert Q(1,709)+4*e/709<Q(1,700)
    assert Q(1,1420)-4*e/709>Q(1,1500)
    rho=4*e*710/709
    D=2*rho/(1-rho)
    gamma=2*(1-upper)
    root_lower=Q(1414213562373,10**12)
    assert root_lower**2<2
    kappa=4*(2-root_lower)/gamma
    tilt=Q(1024,1023)**2
    continuous=tilt*kappa/(1<<(target_bits-1))
    return continuous+(8*(1<<(high_bits-1))*D+8*D*continuous)/(gamma/tilt-8*D)


def window_certificate():
    for h,k,b in [(12,768,512),(24,768,512),(12,736,576),(12,192,832),(24,192,832),(12,128,896)]:
        exponent=power_certificate(h,10,k,b)
        upper=high_only_cap(h)+Fraction(2)**(-exponent)
        print(f'{h:2} high bits + positions {k:3} to {k+b-1:4}: extra success < 2^(-{exponent}), combined endpoint {float(100*upper):.9f}% (rounded)')
    assert middle_tv_squared(12,10,768,512)<Fraction(2)**(-154)
    assert high_only_cap(12)+Fraction(2)**(-77)<Fraction(748,100000)
    assert high_only_cap(24)+Fraction(2)**(-65)<Fraction(889,100000)
