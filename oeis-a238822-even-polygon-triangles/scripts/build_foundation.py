#!/usr/bin/env python3
"""Strictly build the transitive pure-Lean closure of selected monorepo foundations."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import re
import os
import subprocess
import sys

src, out, lean = [Path(x).resolve() for x in sys.argv[1:4]]
roots = sys.argv[4:] or ['TreeReduction','FixedRootTables','OrderedCircle','UnlabelledChords']
version = subprocess.check_output([lean, '--version'], text=True).strip()
assert 'version 4.36.0,' in version and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version
out.mkdir(exist_ok=True, parents=True)
deps={}
def gather(m):
    if m in deps:
        return
    path=src/(m+'.lean')
    info=path.read_text()
    deps[m]={x for x in re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)',info,re.M)
             if x.split('.')[0] not in {'Lean','Std','Init'}}
    for d in deps[m]:
        gather(d)
for m in roots:
    gather(m)
print(version, f'{len(deps)} modules',flush=True)
env=dict(os.environ, LEAN_PATH=str(out))
def run(m):
    r=subprocess.run([lean,'--root='+str(src),'-j1','-DwarningAsError=true','-o',out/(m+'.olean'),
        src/(m+'.lean')],env=env,text=True,capture_output=True)
    if r.returncode:
        raise RuntimeError(f'{m}: {r.stdout}{r.stderr}')
    print(f'PASS {m}',flush=True)
built=set()
remain=set(deps)
active={}
with ThreadPoolExecutor(max_workers=6) as ex:
    while remain or active:
        ready=sorted(m for m in remain if deps[m]<=built)
        for m in ready[:6-len(active)]:
            active[ex.submit(run,m)]=m
            remain.remove(m)
        assert active,remain
        done,_=wait(active,return_when=FIRST_COMPLETED)
        for f in done:
            f.result()
            built.add(active.pop(f))
print(f'PASS: {len(built)} dependency modules',flush=True)
