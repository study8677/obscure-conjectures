#!/usr/bin/env python3
"""Compile in dependency order and recursively audit every source declaration."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess
import tempfile
from time import perf_counter

IMPORT = re.compile(r"^import\s+([A-Za-z0-9_.]+)\s*$", re.M)
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|Lean\.ofReduceBool)\b")
BUILTIN = {"Init", "Lean", "Std"}

def audit_project(root: Path, lean: str, jobs: int, requested) -> None:
    version = subprocess.check_output([lean, "--version"], text=True)
    if not re.search(r"\bversion 4\.36\.0(?:,| )", version):
        raise SystemExit(f"Expected Lean 4.36.0; got {version.strip()}")
    files = {p.stem: p.read_text() for p in root.glob("*.lean")}
    deps = {n: set(IMPORT.findall(s)) for n, s in files.items()}
    audit = (root / "scripts/AxiomAudit.inc").read_text()
    for n, source in files.items():
        if found := FORBIDDEN.search(source):
            raise SystemExit(f"Forbidden token in {n}.lean: {found[0]}")
        for dep in list(deps[n]):
            if dep.split(".")[0] in BUILTIN:
                deps[n].remove(dep)
            elif dep not in files:
                raise SystemExit(f"Unsupported import or missing module {dep} in {n}")
    if requested:
        selected = set()
        def include(name):
            if name not in files:
                raise SystemExit(f"Not a project source module: {name}")
            if name not in selected:
                selected.add(name)
                for dep in deps[name]:
                    include(dep)
        for name in requested:
            include(Path(name).stem)
        files = {name: files[name] for name in selected}
        deps = {name: deps[name] for name in selected}
    if not files:
        raise SystemExit("No project modules discovered")
    t0 = perf_counter()
    with tempfile.TemporaryDirectory(prefix="a401089-strict-") as tmp:
        p = Path(tmp)
        build = p / "build"
        instrumented = p / "audit"
        build.mkdir()
        instrumented.mkdir()
        env = {**os.environ, "LEAN_PATH": str(build)}
        for n, s in files.items():
            (build / f"{n}.lean").write_text(s)
            (instrumented / f"{n}.lean").write_text(f"import Lean\n{s}\n{audit}")
        def step(action, name):
            started = perf_counter()
            args = [lean, "-j1", "-DwarningAsError=true"]
            if action == "build":
                args += ["-o", str(build / f"{name}.olean")]
            args += [f"{name}.lean"]
            cwd = build if action == "build" else instrumented
            result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, check=False)
            return result, perf_counter()-started

        built, active, todo, completed = set(), {}, set(files), {}
        ready_audit = set()
        clean_build_time = None
        with ThreadPoolExecutor(max_workers=jobs) as workers:
            while todo or ready_audit or active:
                launch = []
                # Prefer builds to unlock the dependency graph; use idle slots to audit.
                for name in sorted(todo):
                    if deps[name] <= built and len(active)+len(launch) < jobs:
                        launch.append(("build", name))
                for name in sorted(ready_audit):
                    if len(active)+len(launch) < jobs:
                        launch.append(("audit", name))
                for action, name in launch:
                    (todo if action == "build" else ready_audit).remove(name)
                    active[workers.submit(step, action, name)] = (action, name)
                if not active:
                    raise SystemExit("Dependency cycle or missing build step")
                done, _ = wait(active, return_when=FIRST_COMPLETED)
                for task in done:
                    action, name = active.pop(task)
                    result, elapsed = task.result()
                    print(f"{action}\t{name}\t{elapsed:.3f}s", flush=True)
                    if result.stdout:
                        print(result.stdout.strip(), flush=True)
                    if result.returncode:
                        raise SystemExit(f"{action} failed for {name} ({result.returncode})")
                    if action == "build":
                        built.add(name)
                        ready_audit.add(name)
                        if built == set(files):
                            clean_build_time = perf_counter() - t0
                    else:
                        match = re.search(r"audited (\d+) local constants", result.stdout)
                        if not match:
                            raise SystemExit(f"Missing local audit count in {name}")
                        completed[name] = int(match[1])
        assert set(completed) == set(files) and clean_build_time is not None
        print(f"Clean compile complete after {clean_build_time:.3f}s (while auditing independent modules).")
        print(f"PASS: {len(completed)} modules, {sum(completed.values())} declarations, {perf_counter()-t0:.3f}s",
              flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=min(3, os.cpu_count() or 1),
                        choices=range(1,5), help="parallel Lean subprocesses")
    parser.add_argument("modules", metavar="MODULE", nargs="*",
                        help="optional project modules; default: all")
    opt = parser.parse_args()
    audit_project(Path(__file__).resolve().parents[1],
                  os.environ.get("LEAN_BIN", "lean"), opt.jobs, opt.modules)
