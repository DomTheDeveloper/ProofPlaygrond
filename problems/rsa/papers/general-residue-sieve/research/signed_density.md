# How often can one of four neighboring gcds be large?

Sample two distinct primes uniformly in [X,2X]. For ε,η in {−1,+1}, let h(ε,η)=gcd(p−ε,q−η). For 2≤H≤2X, the fraction of pairs for which any of the four gcds is at least H satisfies

    O((log X)²/H + (log X)³/X).

**Proof.** If h(ε,η)≥H, there is some integer H≤k≤2X+1 dividing both shifted values (one may take the gcd itself). For fixed k the two integers must be in prescribed residue classes, so at most (X/k+2)² ordered integer pairs are possible. Summation over k is O(X²/H+X log X), uniformly for H≥2. There are four sign choices. By the prime number theorem the number of ordered distinct prime pairs in the interval is asymptotic to X²/(log X)². Division gives the bound. Counting ordered or unordered pairs changes no fraction when the event is symmetric.

In particular take H=(log X)³. Outside a proportion tending to zero all four common divisors are below this threshold. On those products U*=min_{ε,η} min(p−ε,q−η)/h(ε,η) is at least (X−1)/(log X)³. Since N is of order X², the sufficient-width parameter sqrt(U*) is N^{1/4−o(1)} on a density-one population. Choosing the best of the four common divisors alone does not give a uniformly small parameter, regardless of how accurately it is estimated. This counts the parameter; incidental collisions, other probes and other algorithms may terminate sooner.
