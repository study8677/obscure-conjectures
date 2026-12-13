#!/usr/bin/env python3
"""Run small cold-build driver regressions. This does not build the D20 proof."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def run_trial(root, sources, *, mode=None, expected, forbidden_output=None):
    lean_dir = root / "lean"
    for entry in lean_dir.iterdir():
        entry.unlink()
    for name, body in sorted(sources.items()):
        (lean_dir / f"{name}.lean").write_text(body, encoding="utf-8")
    (root / "LEAN_MODULES.txt").write_text("".join(f"{m}\n" for m in sorted(sources)))
    (root / "LEAN_SOURCES.sha256").write_text("".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n"
        for p in sorted(lean_dir.iterdir())))
    if mode == "digest":
        with (lean_dir / "TestD20Leaf.lean").open("a") as handle:
            handle.write("\n")
    options = ["--preflight-only"] if mode in {"digest", "closure", "preflight"} else []
    res = subprocess.run([sys.executable, "-O", str(root / "scripts" / "verify_lean.py"), *options],
                         env={**os.environ, "JOBS": "2"}, capture_output=True, text=True)
    report = res.stdout + res.stderr
    expect_success = mode in {None, "preflight"}
    if (res.returncode == 0) != expect_success or expected not in report:
        raise RuntimeError(f"unexpected {mode} test status: {res.returncode}\n{report}")
    if forbidden_output and forbidden_output in report:
        raise RuntimeError(f"unexpected {mode} test output\n{report}")


def main():
    scripts = Path(__file__).resolve().parent
    driver = (scripts / "verify_lean.py").read_bytes()
    audit_src = (scripts.parent / "lean" / "AuditTwentiethPaper.lean").read_text()
    unit_audit = "import Lean\nimport TestD20Leaf\n" + audit_src.split("\n", 1)[1]
    cases = {"AuditTwentiethPaper": unit_audit,
             "TestD20Leaf": "theorem unit : 1+1=2 := rfl\n"}
    with tempfile.TemporaryDirectory(prefix="awgn-d20-driver-unit-") as folder:
        root = Path(folder)
        (root / "scripts").mkdir()
        (root / "scripts" / "verify_lean.py").write_bytes(driver)
        (root / "lean").mkdir()
        run_trial(root, cases, mode="preflight", expected="PREFLIGHT ONLY: 2 pinned modules",
                  forbidden_output="PASS: 2 strict modules")
        run_trial(root, cases, expected="audited 1 declarations in 1 project modules")
        run_trial(root, cases, mode="digest", expected="source digest mismatch")
        run_trial(root, {**cases, "Untouched": "theorem unseen : True := trivial\n"},
                  mode="closure", expected="modules outside the recursive audit")
        run_trial(root, {**cases, "AuditTwentiethPaper": "import TestD20Leaf\n"},
                  mode="no census", expected="produced no nonempty declaration census")
        run_trial(root, {**cases, "TestD20Leaf": "theorem unit : True := by sorry\n"},
                  mode="forbidden token", expected="forbidden source token sorry")
    print("PASS: 6 cold-build driver regressions (not a D20 proof build)")


if __name__ == "__main__":
    main()
