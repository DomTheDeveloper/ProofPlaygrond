"""Rebuild the seven volumes from the source files. Requires pdflatex and standard TeX Live packages."""
import argparse,os,shutil,subprocess,tempfile
from pathlib import Path
R=Path(__file__).resolve().parent
VOLUMES=['missing-digits','middle-bits','prefix-baselines','sawtooth','main/product-hulls','pascal','carries']

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('volumes',nargs='*')
    selected=ap.parse_args().volumes or VOLUMES
    env=os.environ.copy()
    env.setdefault('SOURCE_DATE_EPOCH','1795824000')
    for name in selected:
        if name not in VOLUMES:ap.error('unknown volume '+name)
        with tempfile.TemporaryDirectory(prefix='rsa-tex-') as out:
            args=['pdflatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode',
                  '-output-directory='+out,'paper.tex']
            for _ in range(2):
                p=subprocess.run(args,cwd=R/name,capture_output=True,text=True,encoding='utf-8',errors='replace',env=env)
                if p.returncode: raise RuntimeError(name+'\n'+p.stdout[-3500:])
            log=(Path(out)/'paper.log').read_text(errors='replace')
            if 'There were undefined references' in log or 'Missing character:' in log:
                raise RuntimeError(name+' contains an unresolved reference or unavailable glyph')
            shutil.copyfile(Path(out)/'paper.pdf',R/name/'paper.pdf')
            print(name,flush=True)
