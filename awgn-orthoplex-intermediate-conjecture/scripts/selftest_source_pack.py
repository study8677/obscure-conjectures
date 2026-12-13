#!/usr/bin/env python3
"""Check that the source-pack reader rejects three ordinary integrity failures."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]

def verify(root, target):
    return subprocess.run(
        [sys.executable, str(root / "scripts" / "unpack_sources.py"), str(target)],
        capture_output=True, text=True, check=False,
    )

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

with tempfile.TemporaryDirectory(prefix="awgn-d21-source-pack-test-") as tmp:
    p = Path(tmp)
    for mode, expected in (
        ("damaged-chunk", "corrupted archive part"),
        ("wrong-archive-digest", "archive SHA256 mismatch"),
        ("wrong-source-digest", "source SHA256 mismatch"),
    ):
        root = p / mode
        (root / "scripts").mkdir(parents=True)
        shutil.copyfile(ROOT / "scripts" / "unpack_sources.py", root / "scripts" / "unpack_sources.py")
        shutil.copyfile(ROOT / "LEAN_SOURCES.sha256", root / "LEAN_SOURCES.sha256")
        shutil.copytree(ROOT / "sources", root / "sources")
        arch = root / "sources" / "archive.json"
        info = json.loads(arch.read_text())
        if mode == "damaged-chunk":
            part = root / "sources" / info["parts"][0]["name"]
            buf = bytearray(part.read_bytes())
            buf[-1] ^= 1
            part.write_bytes(buf)
        elif mode == "wrong-archive-digest":
            info["sha256"] = "0" * 64
            arch.write_text(json.dumps(info))
        else:
            m = root / "LEAN_SOURCES.sha256"
            m.write_text("0" * 64 + m.read_text()[64:])
        result = verify(root, p / (mode + "-out"))
        require(result.returncode != 0 and expected in result.stderr,
                f"{mode}: {result.returncode}, {result.stderr.strip()}")
        print(f"PASS: rejected {mode}")
