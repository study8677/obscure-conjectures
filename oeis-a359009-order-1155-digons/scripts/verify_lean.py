#!/usr/bin/env python3
from pathlib import Path
import concurrent.futures as cf
import hashlib, os, re, subprocess, sys, tempfile
if not __debug__: raise RuntimeError('Do not disable verification with python -O')
src=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'lean'
pins={name:dg for dg,name in (j.split('  ') for j in (src/'SHA256SUMS').read_text().splitlines())}
assert {p.name for p in src.glob('*.lean')}==set(pins)
deps={}
for f,h in pins.items():
    p=src/f;b=p.read_bytes()
    assert hashlib.sha256(b).hexdigest()==h
    source=b.decode()
    if re.search(r'\b(?:sorry|admit|native_decide|ofReduceBool)\b|(?m:^\s*(?:private\s+)?axiom\b)',source):
        raise ValueError(f'forbidden Lean token in {f}')
    deps[p.stem]={k for row in b.decode().splitlines() if row.startswith('import ')
                  for k in row.split()[1:] if k.split('.')[0] not in ('Lean','Init','Std')}
assert not set().union(*deps.values())-deps.keys()
lean=os.environ.get('LEAN_BIN','lean')
v=subprocess.check_output([lean,'--version'],text=True).strip()
assert 'version 4.36.0' in v and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in v
print(v,flush=True)
def run(f):
    r=subprocess.run([lean,'--threads=1','-DwarningAsError=true','-o',str(Path(tmp)/(f+'.olean')),f+'.lean'],
                     cwd=src,text=True,capture_output=True,env=dict(os.environ,LEAN_PATH=tmp))
    if r.returncode:raise RuntimeError(f'{f}\n{r.stdout}{r.stderr}')
    return r.stdout
with tempfile.TemporaryDirectory() as tmp, cf.ThreadPoolExecutor(max_workers=2) as pool:
    done=set();active={};todo=set(deps)
    print('CLEAN START: empty object directory',flush=True)
    while todo or active:
        for f in sorted(todo):
            if len(active)==2:break
            if deps[f]<=done:
                active[pool.submit(run,f)]=f;todo.remove(f)
        if not active:raise RuntimeError('no ready node')
        finished,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
        for task in finished:
            f=active.pop(task);s=task.result();done.add(f)
            if len(done)%20==0 or f=='Audit1155Complete':print(f'{len(done)}/{len(deps)} {f}',flush=True)
            if f=='Audit1155Complete':
                assert re.search(r'A359009 order-1155 audit: \d+ declarations in \d+ project modules',s)
                print(s.strip(),flush=True)
    print(f'PASS: {len(done)} strict modules including audit root',flush=True)
