#!/usr/bin/env python3
from pathlib import Path
import concurrent.futures as cf
import hashlib, os, re, subprocess, sys, tempfile
src=Path(sys.argv[1]).resolve()
pins={name:dg for dg,name in (j.split('  ') for j in (src/'SHA256SUMS').read_text().splitlines())}
assert {p.name for p in src.glob('*.lean')}==set(pins)
deps={}
for f,h in pins.items():
    p=src/f;b=p.read_bytes()
    assert hashlib.sha256(b).hexdigest()==h
    if re.search(r'\b(?:sorry|admit|native_decide)\b|Lean\.ofReduceBool', b.decode()):
        raise ValueError(f'forbidden proof primitive in {f}')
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
with tempfile.TemporaryDirectory() as tmp, cf.ThreadPoolExecutor(max_workers=8) as pool:
    done=set();active={};todo=set(deps)
    print('CLEAN START: empty object directory',flush=True)
    while todo or active:
        for f in sorted(todo):
            if len(active)==8:break
            if deps[f]<=done:
                active[pool.submit(run,f)]=f;todo.remove(f)
        if not active:raise RuntimeError('no ready node')
        finished,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
        for task in finished:
            f=active.pop(task);s=task.result();done.add(f)
            if len(done)%20==0 or f=='AuditA359009Even':print(f'{len(done)}/{len(deps)} {f}',flush=True)
            if f=='N106Count212':
                expected = "'N106.at_least_212_distinct_bounded_digons_106' depends on axioms: [propext, Classical.choice, Quot.sound]"
                if expected not in s:
                    raise RuntimeError("missing or different theorem axiom report")
                print(expected, flush=True)
            if f=='AuditA359009Even':
                assert 'A359009 even-disproof audit: 3731 declarations in 140 project modules' in s
                print(s.strip(),flush=True)
    print(f'PASS: {len(done)} strict modules including audit root',flush=True)
