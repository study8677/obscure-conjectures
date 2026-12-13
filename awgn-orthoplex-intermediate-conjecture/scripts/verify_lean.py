#!/usr/bin/env python3
"""Compile the exact source closure into an empty directory, then audit it."""
import heapq
from collections import defaultdict
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib, os, re, subprocess, tempfile

args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--preflight-only", action="store_true",
                  help="check toolchain, source pins and import closure; do not compile or audit")
args = args.parse_args()

def require(condition, error):
    if not condition:
        raise RuntimeError(str(error))

root = Path(__file__).resolve().parents[1]
materialized = None
if (root/'sources'/'archive.json').is_file():
    materialized = tempfile.TemporaryDirectory(prefix='awgn-d20-checked-sources-')
    subprocess.run([os.environ.get('PYTHON','python3'), str(root/'scripts'/'unpack_sources.py'), materialized.name],check=True)
    source = Path(materialized.name)
else:
    source = root / "lean"
lean = os.environ.get("LEAN_BIN", "lean")
version = subprocess.check_output([lean,"--version"],cwd=root,text=True)
require("version 4.36.0," in version, version)
print(version.strip(),flush=True)
modules = (root / "LEAN_MODULES.txt").read_text().splitlines()
pins = {}
for line in (root / "LEAN_SOURCES.sha256").read_text().splitlines():
    digest, file = line.split("  ", 1)
    require(re.fullmatch(r"[A-Za-z0-9_]+\.lean", file) and file not in pins,
            f"invalid or duplicate manifest path: {file}")
    require(re.fullmatch(r"[0-9a-f]{64}", digest), f"invalid manifest digest: {file}")
    pins[file] = digest
require(len(modules) == len(set(modules)), "duplicate module")
require({m + ".lean" for m in modules} == set(pins), "module and digest manifests differ")
require({p.name for p in source.glob("*.lean")} == set(pins), "source tree differs from manifest")
for file, expected in sorted(pins.items()):
    require(hashlib.sha256((source / file).read_bytes()).hexdigest() == expected,
            f"source digest mismatch: {file}")
deps = {}
for p in sorted(source.glob("*.lean")):
    s = p.read_text()
    # Strip comments only for the source-token screen; kernel audit below
    # separately verifies all actual project declarations recursively.
    # Strip string literals before comment markers, so a marker inside a
    # literal cannot suppress the following source code in this screen.
    plain = re.sub(r'"(?:\\.|[^"\\])*"', '""', s)
    plain = re.sub(r"/-.*?-/", "", plain, flags=re.S)
    plain = re.sub(r"--[^\n]*", "", plain)
    bad = re.search(r"\b(sorry|admit|axiom|native_decide)\b|Lean\.ofReduceBool",plain)
    if bad:
        raise ValueError(f"{p.name}: forbidden source token {bad.group(0)}")
    upstream = set()
    for match in re.finditer(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+([^\n]+)",
                             plain, re.M):
        upstream.update(x for x in match.group(1).split()
                        if x.split(".")[0] not in {"Lean", "Std", "Init"})
    deps[p.stem] = upstream
audit = "AuditIntermediatePaper"
require(audit in deps, f"missing audit root: {audit}")
unknown = set().union(*deps.values()) - set(deps)
require(not unknown, f"missing project dependencies: {sorted(unknown)}")
reachable = set()
frontier = [audit]
while frontier:
    node = frontier.pop()
    if node not in reachable:
        reachable.add(node)
        frontier.extend(deps[node] - reachable)
uncovered = set(deps) - reachable
require(not uncovered, f"modules outside the recursive audit: {sorted(uncovered)}")
pending = {m: len(d) for m, d in deps.items()}
children = defaultdict(list)
for m, upstream in deps.items():
    for dep in upstream:
        children[dep].append(m)
ready = [m for m, n in pending.items() if not n]
remaining = pending.copy()
queue = ready.copy()
for m in queue:
    for child in children[m]:
        remaining[child] -= 1
        if not remaining[child]:
            queue.append(child)
require(len(queue) == len(deps), "cyclic project imports")
if args.preflight_only:
    print(f"PREFLIGHT ONLY: {len(deps)} pinned modules; no Lean compilation or axiom audit")
    raise SystemExit(0)
jobs = int(os.environ.get("JOBS", min(4,os.cpu_count() or 1)))
require(jobs > 0, "JOBS must be positive")
with tempfile.TemporaryDirectory(prefix="lean-awgn-intermediate-") as out:
    env = dict(os.environ,LEAN_PATH=out)
    def run(m):
        p=subprocess.run([lean,"--root="+str(source),"--threads=1","-DwarningAsError=true","-o",
                          str(Path(out)/(m+".olean")),str(source/(m+".lean"))],
                         cwd=root,env=env,text=True,capture_output=True)
        if p.returncode:
            raise RuntimeError(f"{m}:\n{p.stdout}{p.stderr}")
        return p.stdout
    heapq.heapify(ready)
    built = set()
    active = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while ready or active:
            while ready and len(active) < jobs:
                m = heapq.heappop(ready)
                active[pool.submit(run, m)] = m
            completed, _ = wait(active, return_when=FIRST_COMPLETED)
            for fut in completed:
                m = active.pop(fut)
                stdout = fut.result()
                built.add(m)
                if m == audit:
                    report = re.search(r"Full intermediate paper closure audit: ([1-9]\d*) declarations in ([1-9]\d*) project modules", stdout)
                    require(report, "compiled audit root produced no nonempty declaration census")
                    print(stdout, end="", flush=True)
                elif len(built) % 50 == 0:
                    print(f"compiled {len(built)} / {len(deps)} modules", flush=True)
                for child in children[m]:
                    pending[child] -= 1
                    if not pending[child]:
                        heapq.heappush(ready, child)
    if set(deps) != built:
        raise RuntimeError(f"cyclic imports: {sorted(set(deps) - built)}")
print(f"PASS: {len(deps)} strict modules including AuditIntermediatePaper")
