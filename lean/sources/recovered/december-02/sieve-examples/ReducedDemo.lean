import Sieve.Normalization
import Sieve.ReducedBulk

open CertifiedSieve

-- The record retains the original list and its trailing zero coefficient.
#eval Normalization.automaticRecord [-6, 0, 12, -18, 0]

-- P=1+6x+3x² and E=-3+6x have certified correction period 2 modulo 12.
-- A=3x²-6x has A(x+1)-A(x)=E(x).
def shortPeriodExample : Option ReducedBulk.Plan :=
  ReducedBulk.build [1, 6, 3] [-3, 6] [0, -6, 3] 1 12 2

#eval shortPeriodExample.map (fun plan => plan.cache.size)
#eval shortPeriodExample.map (fun plan => ReducedBulk.query plan 100)

-- True function periodicity can be missed by a coefficient-only certificate.
#eval CertifiedPeriod.periodCheck [0, -1, 0, 1] 2 1

-- The same valid antidifference cannot justify an invalid period.
#eval (ReducedBulk.build [1, 6, 3] [-3, 6] [0, -6, 3] 1 12 1).isSome
