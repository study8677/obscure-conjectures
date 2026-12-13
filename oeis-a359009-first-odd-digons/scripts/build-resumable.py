#!/usr/bin/env python3
"""Strictly build the transitive pure-Lean closure of selected monorepo foundations."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import re
import os
import subprocess
import sys
import tempfile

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
    target = out / (m+'.olean')
    if target.exists() and target.stat().st_mtime_ns >= max(
        [ (src / (m+'.lean')).stat().st_mtime_ns ] +
        [ (out / (x+'.olean')).stat().st_mtime_ns for x in deps[m] ]):
        return
    fd, raw = tempfile.mkstemp(prefix=f".{m}-", suffix=".olean.part", dir=out)
    os.close(fd)
    temp = Path(raw)
    try:
        r=subprocess.run([lean,'--root='+str(src),'-j1','-DwarningAsError=true','-o',temp,
            src/(m+'.lean')],env=env,text=True,capture_output=True)
        if r.returncode:
            raise RuntimeError(f'{m} (exit {r.returncode}): {r.stdout}{r.stderr}')
        os.replace(temp,target)
    finally:
        temp.unlink(missing_ok=True)
    print(f'PASS {m}',flush=True)
built=set()
remain=set(deps)
active={}
jobs=max(1,int(os.environ.get("LEAN_JOBS","2")))
with ThreadPoolExecutor(max_workers=jobs) as ex:
    while remain or active:
        ready=sorted(m for m in remain if deps[m]<=built)
        for m in ready[:jobs-len(active)]:
            active[ex.submit(run,m)]=m
            remain.remove(m)
        assert active,remain
        done,_=wait(active,return_when=FIRST_COMPLETED)
        for f in done:
            f.result()
            built.add(active.pop(f))
print(f'PASS: {len(built)} dependency modules',flush=True)
