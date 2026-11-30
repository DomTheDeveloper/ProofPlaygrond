"""Optional subprocess interface to the exact C++/GMP LLL backend."""
from contextlib import contextmanager
from pathlib import Path
from subprocess import Popen,PIPE


@contextmanager
def native_lll(executable=None):
    exe=Path(executable) if executable else Path(__file__).with_name("exact_lll")
    with Popen([str(exe.resolve())],stdin=PIPE,stdout=PIPE,text=True) as proc:
        def reduce(rows):
            n=len(rows)
            proc.stdin.write(str(n)+" "+" ".join(str(x) for r in rows for x in r)+"\n")
            proc.stdin.flush()
            vals=list(map(int,proc.stdout.readline().split()))
            if len(vals)!=n*n:raise RuntimeError("short reply from GMP backend")
            return [vals[i*n:(i+1)*n] for i in range(n)]
        try:yield reduce
        finally:proc.stdin.close()
