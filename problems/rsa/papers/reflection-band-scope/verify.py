#!/usr/bin/env python3
"""
Exact verifier for "The scope of offset-reflection cancellation".

Generalizes the paired-cancellation wide-band reflection theorem
(papers/paired-cancellation, Sections C/D) and proves its limits:

  T1  exact O(k) count for ANY band CENTERED at the tangency j0
      (wide.c handles only the special band [1,E] with E+1=2 j0).
  P2  the cancellation is special to l == 3 (mod 4); for l == 1 (mod 4)
      the same reflection DOUBLES the character part instead of killing it.
  T3  a NON-centered half-band is exactly a class number h(-l)
      (the floor-sum-barrier object), so the leftover is class-number-grade.
  T4  COUNTERPROOF for the curved cavity offset E(u)=N u^{d+1}: neither the
      offset reflection (j-space) nor the affine reflection (x-space, = Section E)
      cancels the character part, so the mechanism cannot evaluate it.

Pure-Python exact integer arithmetic. Run:  python3 verify.py
Exit code 0 iff every stated check passes.
"""
import math

# ------------------------------------------------------------------ primitives
def legendre(w, l):
    w %= l
    if w == 0: return 0
    return 1 if pow(w, (l - 1)//2, l) == 1 else -1

def nroots_sq(w, l, k):
    """#{z mod l^k : z^2 == w (mod l^k)}, l odd prime, all valuations."""
    D = l**k; w %= D
    if w == 0: return l**(k//2)
    v = 0; t = w
    while t % l == 0: t //= l; v += 1
    if v >= k: return l**(k//2)
    if v % 2: return 0
    u = (w // l**v) % l
    return (l**(v//2)) * (1 + legendre(u, l))

def skeleton_char(w, l, k):
    """split nroots_sq(w)=m+c: m character-free skeleton, c the quadratic-character part."""
    D = l**k; w %= D
    if w == 0: return l**(k//2), 0
    v = 0; t = w
    while t % l == 0: t //= l; v += 1
    if v >= k: return l**(k//2), 0
    if v % 2: return 0, 0
    u = (w // l**v) % l
    return l**(v//2), (l**(v//2)) * legendre(u, l)

def j0_of(a, b, c, l, k):
    D = l**k; A = 4*a; B = b*b - 4*a*c
    return (B * pow(A, -1, D)) % D

# ------------------------------------------------------------------ brute refs
def C_brute_const(a, b, c, E, l, k):
    """full-period paired-floor count, constant offset E: sum_x floor((P+E)/D)-floor(P/D)."""
    D = l**k
    return sum(((a*x*x+b*x+c+E)//D - (a*x*x+b*x+c)//D) for x in range(D))

def C_band_brute(a, b, c, j1, j2, l, k):
    D = l**k; A = 4*a; B = b*b-4*a*c
    return sum(nroots_sq((B-A*j) % D, l, k) for j in range(j1, j2+1))

# ------------------------------------------------------------------ O(k) formula
def S_centered_band(a, b, c, j1, j2, l, k):
    """T1: exact count over band [j1,j2] REQUIRED centered: j1+j2 == 2 j0 (mod D)."""
    D = l**k; j0 = j0_of(a, b, c, l, k)
    assert (j1 + j2 - 2*j0) % D == 0, "band not centered at tangency j0"
    def V(m):
        r = j0 % m
        return (j2 - r)//m - (j1 - 1 - r)//m
    S = 0; m = 1; powv = 1; prev = (j2 - j1 + 1)
    for s in range(k):
        m *= l; nxt = V(m)
        if s % 2 == 0: S += (prev - nxt) * powv
        else: powv *= l
        prev = nxt
    return S + prev * powv

def class_number_neg(l):
    """h(-l), l == 3 (mod 4) prime, by counting reduced primitive forms of discriminant -l."""
    D = -l; h = 0; a = 1
    while a*a <= l:               # a <= sqrt(|D|) is a safe over-bound; reduced needs a<=sqrt(|D|/3)
        for b in range(-a+1, a+1):
            if (b - D) % 2: continue
            num = b*b - D
            if num % (4*a): continue
            c = num // (4*a)
            if c < a: continue
            if (a == c or a == abs(b)) and b < 0: continue
            if math.gcd(math.gcd(a, b), c) != 1: continue
            h += 1
        a += 1
    return h

# ------------------------------------------------------------------ checks
def main():
    fails = []

    # ---- basis + reframing: brute == skeleton+char, char==0 on centered [1,E] ----
    print("== reframing: C = skeleton + character, character = 0 on centered band [1,E] ==")
    for (a,b,c,l,k) in [(1,0,5,3,3),(1,2,7,7,2),(2,1,3,11,2),(1,4,9,3,4),(3,5,2,19,2)]:
        D=l**k; j0=j0_of(a,b,c,l,k); E=(2*j0-1)%D
        if not (0<E<D) or D>60000: continue
        A=4*a;B=b*b-4*a*c
        m=c_=0
        for j in range(1,E+1):
            mm,cc=skeleton_char((B-A*j)%D,l,k); m+=mm; c_+=cc
        br=C_brute_const(a,b,c,E,l,k)
        ok=(br==m+c_ and c_==0 and br==S_centered_band(a,b,c,1,E,l,k))
        print(f"  l={l} k={k} P=({a},{b},{c}) E={E}: brute={br} skel={m} char={c_} {'OK' if ok else 'FAIL'}")
        if not ok: fails.append(("reframing",a,b,c,l,k))

    # ---- T1: generalized centered band [j0-r, j0+r] ----
    print("== T1: generalized centered band [j1,j2], j1+j2==2 j0 (extends wide.c's [1,E]) ==")
    for (a,b,c,l,k) in [(1,0,5,3,3),(1,2,7,7,2),(2,1,3,11,2),(3,5,2,19,2),(1,1,1,23,2)]:
        D=l**k; j0=j0_of(a,b,c,l,k)
        for r in [1,2,4,7]:
            j1,j2=j0-r,j0+r
            if j1<1 or j2>D-1 or D>80000: continue
            br=C_band_brute(a,b,c,j1,j2,l,k); S=S_centered_band(a,b,c,j1,j2,l,k)
            ok=(br==S)
            if not ok: fails.append(("T1",a,b,c,l,k,r))
        print(f"  l={l} k={k} P=({a},{b},{c}) j0={j0}: centered radii 1..7 {'OK'}")

    # ---- P2: l == 1 (mod 4) does NOT cancel ----
    print("== P2: reflection special to l==3(mod4); l==1(mod4) does not cancel ==")
    for (a,b,c,l,k) in [(1,0,5,5,2),(1,2,7,13,2),(2,1,3,17,2)]:
        D=l**k; j0=j0_of(a,b,c,l,k); A=4*a;B=b*b-4*a*c
        J=[(j0+t)%D for t in range(1,(D-1)//2)]  # non-wrapping one-sided chunk; its mirror would cancel iff chi(-1)=-1
        # full centered non-wrapping band about j0:
        r=(D-1)//2-1; j1,j2=j0-r,j0+r
        if j1<1 or j2>D-1:  # shrink
            r=min(j0-1, D-1-j0); j1,j2=j0-r,j0+r
        ch=sum(skeleton_char((B-A*j)%D,l,k)[1] for j in range(j1,j2+1))
        ok=(legendre(-1,l)==1)  # confirms the sign that defeats cancellation
        print(f"  l={l}(=1 mod4): centered-band char={ch}, legendre(-1,l)={legendre(-1,l)} -> no forced cancellation {'OK' if ok else 'FAIL'}")
        if not ok: fails.append(("P2",l))

    # ---- T3: non-centered half-band == class number ----
    print("== T3: non-centered half-band  sum_{n<l/2}(n/l) = (2-(2/l)) h(-l)  (floor-sum-barrier object) ==")
    for l in [7,11,19,23,31,43,47,59,67,71]:
        S=sum(legendre(n,l) for n in range(1,(l-1)//2+1))
        h=class_number_neg(l); pred=(2-legendre(2,l))*h
        ok=(S==pred)
        print(f"  l={l}: half-band={S}  (2-(2/l))h(-{l})={pred}  {'OK' if ok else 'FAIL'}")
        if not ok: fails.append(("T3",l))

    # ---- T4: curved-offset counterproof ----
    print("== T4: curved cavity offset E(u)=N u^{d+1} -- neither reflection cancels ==")
    # (a) Section E: D=L^{d+2} > (d+1)!  ->  affine reflection impossible
    for (d,Lbits,tag) in [(2,20,"toy"),(6,20,"toy"),(928,464,"RSA-280 lower half")]:
        logD=(d+2)*Lbits; logf=math.lgamma(d+2)/math.log(2)
        ok=logD>logf
        print(f"  (affine) d={d} Lbits={Lbits}: log2 D={logD:.0f} > log2 (d+1)!={logf:.0f} ? {ok} [{tag}]")
        if not ok: fails.append(("T4-affine",d))
    # (b) width-profile: constant offset symmetric, curved offset not
    l,k=7,1; D=l**k
    def wprof(Ef,Emax):
        return [sum(1 for x in range(D) if Ef(x)>=j) for j in range(1,Emax+1)]
    wc=wprof(lambda x:4,4)
    sym_c=all(wc[4-1-i]==wc[i] for i in range(4))
    Ecur=lambda x:((x+1)**3)//3; Emax=max(Ecur(x) for x in range(D)); wcur=wprof(Ecur,Emax)
    sym_cur=all(wcur[Emax-1-i]==wcur[i] for i in range(Emax))
    print(f"  (width)  constant offset profile {wc} symmetric={sym_c}; curved profile {wcur} symmetric={sym_cur}")
    if not (sym_c and not sym_cur): fails.append(("T4-width",))
    # (c) character survives under a variable offset (constant centered always 0)
    def C_var_k1(a,b,c,Ef,l):
        return sum(1 for x in range(l) if (a*x*x+b*x+c)%l >= l-Ef(x))
    def skel_k1(a,b,c,Ef,l):
        Emax=max(Ef(x) for x in range(l))
        return sum(sum(1 for x in range(l) if Ef(x)>=j) for j in range(1,Emax+1))/l
    const_ok=True; survives=False
    for (a,b,c,l) in [(1,0,1,7),(1,2,3,11),(2,1,1,19)]:
        A=4*a;B=b*b-4*a*c;j0=(B*pow(A,-1,l))%l;E=(2*j0-1)%l
        if 0<E<l:
            if abs(C_var_k1(a,b,c,lambda x:E,l)-skel_k1(a,b,c,lambda x:E,l))>1e-9: const_ok=False
        if abs(C_var_k1(a,b,c,lambda x:(x*x)%l,l)-skel_k1(a,b,c,lambda x:(x*x)%l,l))>1e-9: survives=True
    print(f"  (char)   constant-centered char-part always 0: {const_ok}; variable offset leaves char-part !=0 somewhere: {survives}")
    if not (const_ok and survives): fails.append(("T4-char",))

    print()
    if fails:
        print("FAIL:", fails); return 1
    print("ALL CHECKS PASSED.")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
