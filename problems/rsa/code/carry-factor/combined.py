"""Reproduce the public portfolio on equal-width odd semiprimes."""
from argparse import ArgumentParser
import json
from pathlib import Path

from carry_math import decode
from center_sieve import combined_factor, factor
from public_models import near_center_factor, ranked_masks, scalar_factor


def earlier_stage(n):
    # Replay the earlier experiment's documented size-dependent settings.
    return combined_factor(n) if n.bit_length() <= 64 else factor(n,keys=(1,),shells=False)


def load_model():
    rows = json.loads(Path(__file__).with_name('small-model.json').read_text())
    return {(region,window):(total,ones) for region,window,total,ones in rows}


def public_factor(n,model):
    if n < 9 or n % 2 == 0:
        raise ValueError('expected a positive odd product of same-bit-length primes')
    width = (n.bit_length()+1)//2
    result = earlier_stage(n)
    if result:
        return result
    scalar, budget = scalar_factor(n,width)
    if scalar:
        return scalar
    centered = near_center_factor(n,width,budget)
    if centered:
        return centered
    return decode(n,width,ranked_masks(n,width,model))[0]


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('N',type=int)
    options=parser.parse_args()
    print(public_factor(options.N,load_model()))
