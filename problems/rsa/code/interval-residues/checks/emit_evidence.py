"""Export the unsigned decoder's row combinations and check them independently with Lean."""
import json
from math import gcd, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from decoder import from_directions, recover
from public import lifted_pair


def z(value):
    return hex(value) if value >= 0 else "(-" + hex(-value) + ")"


def array(values):
    return "[" + ",".join(z(x) for x in values) + "]"


def bezout(a, b):
    k = pow(a, -1, b)
    return f"⟨{z(k)}, {z((1-k*a)//b)}, by decide +kernel⟩"


HEADER = """import Budget.Direction
import Budget.Geometry

set_option maxRecDepth 200000
set_option maxHeartbeats 60000000
open Budget Budget.Checker
"""


def write_case(label, n, panel, reference):
    c = {}
    factors, result = recover(n, from_directions(n, panel), errors=8, certificate=c)
    p = min(map(int, reference))
    assert factors == [p] and result["dimension"] == 7
    q = n // p
    assert p*q == n and q in map(int, reference)
    m, lin, const = (c[k] for k in ("M", "linear", "constant"))
    actual = gcd(m, p*p + lin*p + const)
    x = (p - c["offset"]) // c["K"]
    lines = [HEADER, f"namespace Evidence.Case{label}"]
    for name, val in dict(N=n, p=p, q=q, M=m, lin=lin, constTerm=const, A=actual,
                          lo=c["lo"], hi=c["hi"], amin=c["agreement"], center=c["offset"], x=x).items():
        lines.append(f"def {name} : ℤ := {z(val)}")
    lines.append(f'def X : ℕ := {z(c["X"])}')
    for name in ("g", "f", "short"):
        lines.append(f"def {name} : Poly := {array(c[name])}")
    rows = [f"⟨{j},{a},{b},{z(t)},{array(lift)}⟩" for j,a,b,t,lift in c["rows"]]
    lines.append("def rs : List Row := [\n" + ",\n".join(rows) + "]")
    dirs = []
    for row in panel:
        ell, h, u, v, e = row
        roots = {k*k % ell: k for k in range(1, (ell+1)//2)}
        r, b = lifted_pair(row, n, (ell, h, ell**h, roots))
        dirs.append("⟨"+",".join(z(v) for v in (ell,h,u,v,e,r,b))+"⟩")
    lines.append("def dirs : List Direction := [\n" + ",\n".join(dirs) + "]")
    lines += [
        "theorem inputs : p*q=N ∧ lo≤p ∧ p≤hi ∧ p=center+2*x ∧ amin≤A := by decide +kernel",
        "theorem panel : dirs.length=64 ∧ (dirs.map Direction.ell).Nodup ∧\n"
        "    (dirs.map modulus).prod=M ∧ dirs.all (validDirection N lin constTerm)=true ∧\n"
        "    (dirs.filter (fitsPrimePower p q)).length=56 ∧ (dirs.filter (missesPrime p q)).length=8 := by decide +kernel",
        "theorem coverage_number : 2^" + str((c["agreement"]//prod(1+2*d[1] for d in panel)).bit_length()-1)
        + " * (dirs.map (fun d => 1+2*d.exponent)).prod < amin.natAbs := by decide +kernel",
        "theorem all_rows : rs.all (valid N M 3 3 g f)=true := by decide +kernel",
        "theorem assembled : assemble N M 3 3 rs=short := by decide +kernel",
        "theorem is_short : weight X short<(lo^3*amin^3).natAbs := by decide +kernel",
        "theorem finite_bound : 7^14*2^42*(N^6*M^12*(X:ℤ)^21)^4 < (lo^3*amin^3)^28 := by decide +kernel",
        "theorem vanishes : eval x short=0 := by\n"
        "  rw [← assembled]\n"
        "  apply checker_root (p:=p) (A:=A) (X:=X) 3 3 g f rs\n"
        "  · decide +kernel\n  · decide +kernel\n"
        f"  · exact {bezout(p,actual)}\n"
        "  · decide +kernel\n  · decide +kernel\n  · exact all_rows\n  · decide +kernel\n"
        "  · rw [assembled]\n    exact is_short.trans_le (by decide +kernel)",
        f"end Evidence.Case{label}"]
    (ROOT.parents[1]/"lean/projects/interval-residues"/f"Budget/Case{label}.lean").write_text("\n\n".join(lines)+"\n")


def geometry():
    v=json.loads((ROOT/'checks/structured.json').read_text())
    n,p,q=map(int,(v['N'],v['p'],v['q']))
    B, E = 2**256, 2**763
    u,vv=q,p
    a0,b0,a1,b1=0,1,1,0
    while True:
        d,r=divmod(u,vv)
        a,b=d*a1+a0,d*b1+b0
        if b>B:
            break
        a0,b0,a1,b1=a1,b1,a,b
        u,vv=vv,r
    assert b*E+B*abs(a*p-b*q)<p and gcd(a,b)==1
    lines=[HEADER, "namespace Evidence.Reflection"]
    for name,val in dict(N=n,p=p,q=q).items():
        lines.append(f"def {name} : ℕ := {z(val)}")
    lines.extend([
        "theorem product : p*q=N ∧ N.log2+1=2048 ∧ p.log2+1=1024 ∧ q.log2+1=1024 := by decide +kernel",
        "theorem center : N.sqrt+(2*N).sqrt+612=3*p := by decide +kernel",
        "theorem selected : Nat.gcd N (N.sqrt+(2*N).sqrt+612)=p := by decide +kernel",
        "theorem batch : reflectionBatch N=p := by decide +kernel",
        "theorem excluded (a b : ℤ) (positive : 0<b) (small : b≤2^256) :\n"
        "    2^763 < |a*(p:ℤ)-b*(q:ℤ)| := by\n"
        f"  apply exclude_directions (a₀:={z(a)}) (b₀:={z(b)}) (B:=2^256) _ _ _ _ a b positive small\n"
        "  · decide +kernel\n  · decide +kernel\n"
        f"  · exact {bezout(b,a)}\n  · decide +kernel",
        "end Evidence.Reflection"])
    (ROOT.parents[1]/"lean/projects/interval-residues/Budget/Reflection.lean").write_text("\n\n".join(lines)+"\n")


if __name__ == "__main__":
    cases=json.loads((ROOT/'data/examples.json').read_text())
    panels=json.loads((ROOT/'data/unsigned.json').read_text())
    labels={str(r['label']):(r['p'],r['q']) for r in json.loads((ROOT/'checks/example_labels.json').read_text())}
    for case in cases:
        key=str(case['label'])
        write_case(key,int(case['N']),panels[key],labels[key])
    geometry()
