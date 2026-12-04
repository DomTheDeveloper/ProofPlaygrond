# A shared translated mask for the baby exponents

Dom the Developer · December 2026

Allow several residue classes per primitive slope. Let $M$ be a squarefree product of public primes coprime to $N$, with $m$ a multiple of $M$. For $k=ab$ construct $h(k)\bmod M$ such that
$$
 \gcd(aq+bp-h(k),M)=1
$$
for every unit factor pair $pq=N$, every coprime $a,b$, and their true trace $u=aq+bp$.

**Construction.** At a prime $\ell\mid M$ dividing $k$, exactly one coefficient vanishes, so the trace is nonzero modulo $\ell$; choose $h_\ell(k)=0$. Otherwise take $t=bp$ modulo $\ell$. The trace is $t+kN/t$. Its image is contained in a proper subset of the field, since there are only $\ell-1$ possible unit inputs. Choose the first missing residue $h_\ell(k)$. CRT combines them into a single translation $h(k)$, depending only on $kN\bmod M$. The construction and proof work for $\ell=2$.

Set $C=\lceil\sqrt{4kN}\rceil$ and $C'=C-((C-h(k))\bmod M)$. A true sum $u\ge C$ has a unique expression $u=C'+jm+i$ with $j\ge0$ and $0\le i<m$. Because $M\mid m$ and $C'\equiv h(k)\pmod M$, the index $i$ is coprime to $M$. Thus the entire search can share the fixed baby list
$$
 \{\beta^i\bmod N : 0\le i<m,\ \gcd(i,M)=1\}.
$$
Use each giant exponent $aN+b-C'-jm$. At a true tuple its power agrees with the retained baby power modulo $p$. If the original trace upper endpoint is $U$, enumerate $0\le j\le\lfloor(U-C')/m\rfloor$. Since $C-C'<M\le m$, there is at most one additional giant per nonempty row. All original local-order guards and exact global-match recovery still apply. No extra per-slope baby arrays are needed.

**Budget bound.** Write $\delta=\varphi(M)/M$. The number of retained babies is exactly $m\delta$. For $ab\le r$, the total number of giant marks is
$$
 O\!\left(r\log(2r)+\frac{\sqrt N\log(2r)}{m\sqrt r}\right).
$$
Indeed, the total number of slope labels is $O(r\log(2r))$ and $\sum_{ab\le r}(ab)^{-1/2}=O(\sqrt r\log(2r))$. The extra integer ceiling and the translated starts add only a constant per slope. Choose the primorial through $c\log N$ for fixed $0<c<1/5$. By the prime number theorem and Mertens' product estimate $M=N^{c+o(1)}$ and $\delta\asymp1/\log\log N$. If a wheel prime divides $N$, the preliminary gcd checks reveal it. Otherwise choose
$$
 r\asymp N^{1/5}(\log N)^{-2/5}\delta^{2/5},\qquad
 m\asymp r\log N/\delta.
$$
Rounding $m$ up to the next multiple of $M$ does not affect its asymptotic order. Substitution yields a total stored-mark upper bound
$$
 O\!\left(N^{1/5}(\log N)^{3/5}(\log\log N)^{-2/5}\right).
$$
The same optimization with $M=1$ yields $O(N^{1/5}(\log N)^{3/5})$. This comparison counts explicit baby and giant marks in the full cover. Exponent generation, order guards, preprocessing, sorting and polynomial arithmetic all have separate costs. In particular a direct guard loop through $m$ remains longer than the thinned baby list. No improvement in the complete bit-complexity bound follows from the count alone.

The counting replay validates 1,426 true tuples with their local power matches. At the 72-bit input $3168138414521164122221$ with $r=19961$, the two menus at matched $m=19980$ had 92,464 plain marks and 77,822 marks for $M=30$. At $m=20790$ they had 92,880 and 76,887 marks for $M=2310$. The script counts full pre-search menus and does not time factor recovery. Run `python translated_mask_checks.py` alongside the primitive engine.

Public congruence wheels and translated residue sets are established techniques. [Harvey and Hittmeir](https://doi.org/10.1090/mcom/3708) give a logarithmic improvement for a different lattice algorithm; [Stănică](https://arxiv.org/abs/2611.06580) develops simultaneous translations of quadratic-image classes for a stronger asymptotic sieve. This note gives a simple counting construction for the original weighted-multiplier menu.
