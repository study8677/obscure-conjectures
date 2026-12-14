#!/usr/bin/env python3
from pathlib import Path
import concurrent.futures as cf
import hashlib, os, re, subprocess, sys, tempfile
if not __debug__: raise RuntimeError('Do not disable verification with python -O')
src=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'lean'
allpins = dict((name,dg) for dg,name in
               (j.split('  ') for j in (src.parent/'SHA256SUMS').read_text().splitlines()))
for name,dg in allpins.items():
    assert hashlib.sha256((src.parent/name).read_bytes()).hexdigest()==dg,name
pins={name.removeprefix('lean/'):dg for name,dg in allpins.items() if name.startswith('lean/')}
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
    if r.returncode:raise RuntimeError(f'{f}: Lean exited {r.returncode}\n{r.stdout}{r.stderr}')
    return r.stdout
jobs = int(os.environ.get('LEAN_JOBS','2'))
assert jobs>=1
# All three inventories must agree before starting a clean build.
def scope(items, pattern):
    return {int(m[1]) for name in items if (m := re.fullmatch(pattern, name))}
orders = scope(deps, r'Order(\d+)Audit')
completed = scope(deps, r'Order(\d+)Complete')
certified = scope(allpins, r'certificates/odd(\d+)-windows\.json')
if not orders or orders != completed or orders != certified:
    raise ValueError(f'audit ({sorted(orders)}), complete ({sorted(completed)}), '
                     f'and certificate ({sorted(certified)}) scopes must match and be nonempty')
audited = set()
def heavy(f):
    return bool(re.fullmatch(r'N1155RootCheck\d+', f))
with tempfile.TemporaryDirectory() as tmp, cf.ThreadPoolExecutor(max_workers=jobs) as pool:
    done=set();active={};todo=set(deps)
    print('CLEAN START: empty object directory',flush=True)
    while todo or active:
        for f in sorted(todo):
            if len(active)==jobs or any(heavy(x) for x in active.values()):break
            if deps[f]<=done and (not heavy(f) or not active):
                active[pool.submit(run,f)]=f;todo.remove(f)
        if not active:raise RuntimeError('no ready node')
        finished,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
        for task in finished:
            f=active.pop(task);s=task.result();done.add(f)
            match = re.fullmatch(r'Order(\d+)Audit', f)
            if len(done)%20==0 or match or heavy(f):print(f'{len(done)}/{len(deps)} {f}',flush=True)
            if match:
                n = int(match[1])
                assert re.search(rf'Order{n} audit: \d+ declarations in \d+ project modules',s)
                audited.add(n)
                print(s.strip(),flush=True)
    assert audited == orders
    print(f'PASS: {len(done)} strict modules including audit root',flush=True)
