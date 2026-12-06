"""Regression fixtures for an audit driver; not part of the theorem sources."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]

def run_fixture(label: str, source: str, wanted: str, ok: bool) -> None:
    with tempfile.TemporaryDirectory(prefix="a401089-audit-fixture-") as d:
        p = Path(d)
        scripts = p / "scripts"
        scripts.mkdir()
        for name in ("audit_lean.py", "AxiomAudit.inc"):
            shutil.copy2(ROOT / "scripts" / name, scripts)
        (p / "Fixture.lean").write_text(source)
        out = subprocess.run(["python3", str(scripts / "audit_lean.py"), "--jobs", "1"],
                             text=True, encoding="utf-8", stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, check=False)
        assert (out.returncode == 0) == ok, out.stdout
        assert wanted in out.stdout, out.stdout
        print(label, "PASS", flush=True)

run_fixture("build + audit ordinary declaration", "import Init\ntheorem t : True := True.intro\n",
            "PASS: 1 modules", True)
run_fixture("exact build cannot borrow the audit's import",
            "import Init\ndef t := @Lean.Meta.inferType\n",
            "build failed for Fixture", False)
run_fixture("instrumented audit rejects a local axiom",
            "import Init\naxiom fabricated : True\n",
            "local axiom: fabricated", False)
