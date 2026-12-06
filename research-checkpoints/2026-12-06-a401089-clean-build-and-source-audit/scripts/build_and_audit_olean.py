"""Exact clean build in a reusable verified workspace, then audit its compiled modules."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

IMPORT = re.compile(r"^import\s+([A-Za-z0-9_.]+)\s*$", re.M)
BAD = re.compile(r"\b(sorry|admit|native_decide|Lean\.ofReduceBool)\b")
BUILTINS = {"Init", "Lean", "Std"}

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def write_json(p, obj):
    q = p.with_suffix(".tmp")
    q.write_text(json.dumps(obj, sort_keys=True) + "\n")
    q.replace(p)

def build(root, work, lean, jobs):
    version = subprocess.check_output([lean, "--version"], text=True)
    if not re.search(r"\bversion 4\.36\.0(?:,| )", version):
        raise SystemExit("Lean 4.36.0 required")
    lean_path = Path(lean).resolve(strict=True)
    ps = {p.stem:p for p in root.glob("*.lean")}
    assert ps and all(re.fullmatch(r"[A-Za-z0-9_]+", k) for k in ps)
    deps = {}
    for n, p in ps.items():
        text = p.read_text()
        assert not BAD.search(text), p
        deps[n] = {x for x in IMPORT.findall(text) if x.split(".")[0] not in BUILTINS}
        assert deps[n] <= ps.keys(), (n, deps[n] - ps.keys())
    fingerprint = {"lean_binary_sha256":sha(lean_path),
                   "lean_version":version.strip(),"flags":["-j1","-DwarningAsError=true"],
                   "sources": {n:sha(p) for n,p in ps.items()}}
    work.mkdir(parents=True,exist_ok=True)
    bd = work/"build"
    manifest = work/"manifest.json"
    if manifest.exists():
        data = json.loads(manifest.read_text())
        assert data["fingerprint"] == fingerprint, "use a fresh workspace for a changed proof source"
    else:
        assert not bd.exists(), "fresh workspace required at first build"
        bd.mkdir()
        for n,p in ps.items():
            (bd/f"{n}.lean").write_bytes(p.read_bytes())
        data = {"fingerprint":fingerprint,"completed":{}}
        write_json(manifest, data)
    assert all(sha(bd/f"{n}.lean")==fingerprint["sources"][n] for n in ps)
    done = set(data["completed"])
    for n in done:
        assert n in ps and deps[n] <= done
        assert sha(bd/f"{n}.olean")==data["completed"][n]
    env = {**os.environ,"LEAN_PATH":str(bd)}
    def step(n):
        t0=time.monotonic()
        q = subprocess.run([str(lean_path), "-j1", "-DwarningAsError=true",
              "-o", f"{n}.olean", f"{n}.lean"], cwd=bd, env=env,
              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if q.returncode:
            raise RuntimeError(q.stdout)
        return n, round(time.monotonic()-t0,3)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        active={}
        while len(done)<len(ps):
            ready=sorted(n for n in ps if n not in done and n not in active.values() and deps[n]<=done)
            for n in ready[:jobs-len(active)]:
                active[pool.submit(step,n)]=n
            assert active, "dependency cycle"
            finished,_=wait(active,return_when=FIRST_COMPLETED)
            for f in finished:
                n,t=f.result()
                active.pop(f)
                done.add(n)
                data["completed"][n]=sha(bd/f"{n}.olean")
                write_json(manifest,data)
                print("BUILD", n, t, len(done), "of",len(ps),flush=True)
    return bd,env,tuple(sorted(ps))

def audit(bd, env, modules, lean):
    target=bd/"AuditCompiledModules.lean"
    header="import Lean\n"+"".join(f"import {n}\n" for n in modules)
    names=", ".join("\x60"+n for n in modules)
    proof=r"""
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[NAMES]
  let mods := env.allImportedModuleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut privCount : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if let some m := mods[idx.toNat]? then
        if targets.contains m then
          if n.toString.startsWith "_private." then privCount := privCount + 1
          if let .axiomInfo _ := ci then throwError "local axiom {n}"
          for a in (← Lean.collectAxioms n) do
            unless #[BTpropext,BTClassical.choice,BTQuot.sound].contains a do
              throwError "forbidden axiom {a} in {n}"
          counts := counts.insert m (counts.getD m 0 + 1)
  let mut total : Nat := 0
  for m in targets do
    let k := counts.getD m 0
    unless k > 0 do throwError "zero declarations imported from {m}"
    logInfo m!"OWNED {m} {k}"
    total := total + k
  logInfo m!"PASS_COMPILED: {targets.size} modules, {total} declarations, {privCount} private names"
"""
    target.write_text(header+proof.replace("NAMES",names).replace("BT","\x60"))
    q=subprocess.run([lean,"-j1","-DwarningAsError=true",target.name],cwd=bd,env=env,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(q.stdout,end="",flush=True)
    if q.returncode or "PASS_COMPILED:" not in q.stdout:
        raise SystemExit("compiled audit failed")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("work",type=Path)
    p.add_argument("--lean",required=True)
    p.add_argument("--jobs",type=int,default=3)
    a=p.parse_args()
    bd,env,modules=build(a.source.resolve(),a.work.resolve(),a.lean,a.jobs)
    audit(bd,env,modules,a.lean)
