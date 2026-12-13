#!/usr/bin/env python3
"""Compile the exact source closure into an empty directory, then audit it."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib, os, re, subprocess, tempfile

root = Path(__file__).resolve().parents[1]
materialized = None
if (root/'sources'/'archive.json').is_file():
    materialized = tempfile.TemporaryDirectory(prefix='awgn-d18-checked-sources-')
    subprocess.run([os.environ.get('PYTHON','python3'), str(root/'scripts'/'unpack_sources.py'), materialized.name],check=True)
    source = Path(materialized.name)
else:
    source = root / "lean"
lean = os.environ.get("LEAN_BIN", "lean")
version = subprocess.check_output([lean,"--version"],cwd=root,text=True)
assert "version 4.36.0," in version and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, version
print(version.strip(),flush=True)
modules = (root / "LEAN_MODULES.txt").read_text().splitlines()
pins = {}
for line in (root / "LEAN_SOURCES.sha256").read_text().splitlines():
    digest, file = line.split("  ", 1)
    assert file not in pins, file
    pins[file] = digest
assert len(modules) == len(set(modules))
assert {m + ".lean" for m in modules} == set(pins)
assert {p.name for p in source.glob("*.lean")} == set(pins)
for file, expected in sorted(pins.items()):
    assert hashlib.sha256((source / file).read_bytes()).hexdigest() == expected, file
deps = {}
for p in sorted(source.glob("*.lean")):
    s = p.read_text()
    # Strip comments only for the source-token screen; kernel audit below
    # separately verifies all actual project declarations recursively.
    plain = re.sub(r"/-.*?-/", "", s, flags=re.S)
    plain = re.sub(r"--[^\n]*", "", plain)
    # Audit commands contain an error message referring to "axiom"; remove
    # string literals from the scan and test the remaining source.
    plain = re.sub(r'"(?:\\.|[^"\\])*"', '""', plain)
    bad = re.search(r"\b(sorry|admit|axiom|native_decide)\b|Lean\.ofReduceBool",plain)
    if bad:
        raise ValueError(f"{p.name}: forbidden source token {bad.group(0)}")
    upstream = set()
    for line in s.splitlines():
        if line.lstrip().startswith(("import ","public import ","private import ","meta import ")):
            upstream.update(x for x in line.split("import ",1)[1].split("--")[0].split()
                            if x.split(".")[0] not in {"Lean","Std","Init"})
    deps[p.stem] = upstream
assert "AuditEighteenthPaper" in deps
assert set().union(*deps.values()) <= deps.keys()
jobs = int(os.environ.get("JOBS", min(8,os.cpu_count() or 1)))
with tempfile.TemporaryDirectory(prefix="lean-awgn-eighteenth-") as out:
    env = dict(os.environ,LEAN_PATH=out)
    def run(m):
        p=subprocess.run([lean,"--root="+str(source),"--threads=1","-DwarningAsError=true","-o",
                          str(Path(out)/(m+".olean")),str(source/(m+".lean"))],
                         cwd=root,env=env,text=True,capture_output=True)
        if p.returncode:
            raise RuntimeError(f"{m}:\n{p.stdout}{p.stderr}")
        return p.stdout
    remaining=set(deps)
    built=set()
    active={}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while remaining or active:
            ready=sorted(m for m in remaining if deps[m] <= built)
            for m in ready[:jobs-len(active)]:
                remaining.remove(m)
                active[pool.submit(run,m)] = m
            if not active:
                raise RuntimeError(f"cyclic imports: {sorted(remaining)}")
            completed,_=wait(active,return_when=FIRST_COMPLETED)
            for fut in completed:
                m=active.pop(fut)
                stdout=fut.result()
                built.add(m)
                if m=="AuditEighteenthPaper":
                    assert "audited 92085 declarations in 6596 project modules" in stdout, stdout
                    print(stdout,end="",flush=True)
                elif len(built)%50==0:
                    print(f"compiled {len(built)} / {len(deps)} modules",flush=True)
print(f"PASS: {len(deps)} strict modules including AuditEighteenthPaper")
