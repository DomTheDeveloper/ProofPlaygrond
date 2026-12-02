"""Author: Dom the Developer. One fixed run; no truth access."""
import hashlib,json,subprocess,sys,time
from pathlib import Path
H=Path(__file__).resolve().parent
def main():
    if (H/'attempts.json').exists() or (H/'truth_exposed.marker').exists():
        raise RuntimeError('The one fixed run has already been used.')
    rows=[]
    for index in range(10):
        started=time.perf_counter_ns()
        try:
            child=subprocess.run([sys.executable,'-I',str(H/'corpus_worker.py'),str(index)],
                                 cwd=H,text=True,capture_output=True,timeout=3.0,check=False)
            lines=[json.loads(line) for line in child.stdout.splitlines() if line.strip()]
            if child.returncode or not lines or lines[-1].get('kind')!='final':
                result={'status':'worker_error','stderr':child.stderr,'index':index,'counts_exact':False}
            else:result=lines[-1];result['counts_exact']=True
        except subprocess.TimeoutExpired as error:
            stdout=error.stdout or b''
            if isinstance(stdout,bytes):stdout=stdout.decode(errors='replace')
            lines=[]
            for line in stdout.splitlines():
                try:lines.append(json.loads(line))
                except ValueError:pass
            result=lines[-1] if lines else {'index':index}
            result['status']='hard_timeout';result['counts_exact']=False
        result['end_to_end_elapsed_ns']=time.perf_counter_ns()-started
        rows.append(result)
        print(json.dumps({'case':index+1,'status':result['status'],
                          'elapsed_ns':result['end_to_end_elapsed_ns']}),flush=True)
    report={'author':'Dom the Developer','completed':True,'truth_accessed':False,'records':rows,
            'freeze_sha256':hashlib.sha256((H/'freeze_manifest.json').read_bytes()).hexdigest(),
            'corpus_sha256':hashlib.sha256((H/'public_corpus.json').read_bytes()).hexdigest()}
    (H/'attempts.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
