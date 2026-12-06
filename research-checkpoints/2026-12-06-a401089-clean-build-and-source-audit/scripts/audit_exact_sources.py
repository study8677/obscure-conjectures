"""Independently audit each source file over the exact compiled dependencies."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib,json,os,re,subprocess
from pathlib import Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main(root,work,lean,jobs):
    manifest=json.loads((work/'manifest.json').read_text())
    fp=manifest['fingerprint']
    assert sha(Path(lean).resolve())==fp['lean_binary_sha256']
    src=fp['sources'];done=manifest['completed'];assert set(src)==set(done)
    bd=work/'build'; audited=work/'source-audits';audited.mkdir(exist_ok=True)
    instruments=work/'source-with-audit';instruments.mkdir(exist_ok=True)
    auditP=root/'scripts'/'AxiomAudit.inc'
    opts=['-j1','-DwarningAsError=true'];env={**os.environ,'LEAN_PATH':str(bd)}
    prior={};proof=sha(auditP)
    for n in src:
        p=root/f'{n}.lean';assert sha(p)==sha(bd/f'{n}.lean')==src[n]
        assert sha(bd/f'{n}.olean')==done[n]
        (instruments/f'{n}.lean').write_text('import Lean\n'+p.read_text()+'\n'+auditP.read_text())
        out=audited/f'{n}.json'
        if out.exists():
            x=json.loads(out.read_text())
            assert x['source']==src[n] and x['audit']==proof
            prior[n]=x['count']
    def test(n):
        p=subprocess.run([lean,*opts,f'{n}.lean'],cwd=instruments,env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode: raise RuntimeError(p.stdout)
        m=re.search(r'audited (\d+) local constants',p.stdout)
        if m is None:raise RuntimeError(p.stdout)
        c=int(m[1]);d={'source':src[n],'audit':proof,'count':c}
        new=audited/f'{n}.tmp';new.write_text(json.dumps(d)+'\n');new.replace(audited/f'{n}.json')
        print(f'AUDITED_SOURCE {n} {c}',flush=True)
        return n,c
    names=sorted(set(src)-set(prior),key=lambda n: -(root/f'{n}.lean').stat().st_size)
    count=dict(prior)
    with ThreadPoolExecutor(jobs) as pool:
        for f in as_completed(pool.submit(test,n) for n in names):
            n,c=f.result();count[n]=c
    for n,c in sorted(count.items()):
        print(f'SOURCE_COUNT {n} {c}')
    print(f'PASS_SOURCE: {len(count)} modules, {sum(count.values())} local declarations',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path);p.add_argument('work',type=Path)
    p.add_argument('--lean',required=True);p.add_argument('--jobs',type=int,default=4)
    a=p.parse_args();main(a.source.resolve(),a.work.resolve(),a.lean,a.jobs)
