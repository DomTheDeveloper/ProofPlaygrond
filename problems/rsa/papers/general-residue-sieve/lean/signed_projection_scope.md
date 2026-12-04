# Four projections

For signs ε,η∈{+1,−1}, form A=p−ε, B=q−η, and E=pq−εη. The identities E=qA+εB and E=pB+ηA show gcd(E,A)=gcd(A,B)=gcd(E,B). They hold for all natural p,q>1, independently of primality. Set g=gcd(A,B). Then the quotients R=A/g and S=B/g are coprime. Any two periods dividing R and S have gcd one. In particular, equality of these periods forces both to equal one.

For p=101 and q=151, all four cases are as follows.

| ε | η | E | A | B | g | R | S |
|---|---|---:|---:|---:|---:|---:|---:|
| +1 | +1 | 15,250 | 100 | 150 | 50 | 2 | 3 |
| +1 | −1 | 15,252 | 100 | 152 | 4 | 25 | 38 |
| −1 | +1 | 15,252 | 102 | 150 | 6 | 17 | 25 |
| −1 | −1 | 15,250 | 102 | 152 | 2 | 51 | 76 |

Cyclic groups of respective sizes A,B map under exponentiation by E to cyclic images of sizes R,S. If the input components are independently uniform, their images are independently uniform and the probability of equal projected periods is 1/(RS). When A=B the images both have size one. Relating the signs to a particular public quadratic algebra, constructing uniform samples, and detecting distinct nontrivial periods are separate obligations. SignedProjection.lean proves the arithmetic and divisibility statements. The distribution statement uses the stated cyclic-group sampling model.
