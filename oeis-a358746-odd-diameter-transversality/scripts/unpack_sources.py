#!/usr/bin/env python3
"""Verify, extract into a temporary clean source tree, then replay Lean."""
import hashlib, io, json, os, re, subprocess, sys, tarfile, tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
sources = root / "sources"
manifest = json.loads((sources / "archive.json").read_bytes())
digest = lambda data: hashlib.sha256(data).hexdigest()
def require(ok, message):
    if not ok:
        raise ValueError(message)

parts = []
for i, part in enumerate(manifest["parts"]):
    name = f"lean-sources.tar.gz.{i:03d}"
    require(name == part["name"], "wrong part name or order")
    data = (sources / name).read_bytes()
    require(len(data) == part["size"] and digest(data) == part["sha256"], f"bad part: {name}")
    parts.append(data)
raw = b"".join(parts)
require(digest(raw) == manifest["sha256"], "bad aggregate digest")
with tempfile.TemporaryDirectory() as d, tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
    dest = Path(d)
    seen = set()
    for member in tar:
        name = member.name
        require(member.isfile() and re.fullmatch(r"(?:[A-Za-z0-9_]+\.lean|SHA256SUMS)", name)
                and name not in seen and member.size <= 10_000_000, f"invalid member: {name}")
        seen.add(name)
        (dest / name).write_bytes(tar.extractfile(member).read())
    require(len(seen) == 65 and "SHA256SUMS" in seen, "source inventory mismatch")
    for name in ("AuditOddRegularNoTangencies.lean", "OddRegularDiscriminant.lean", "OddRegularNoTangencies.lean", "OddTangencyParityObstruction.lean"):
        require((dest / name).read_bytes() == (root / "lean" / name).read_bytes(), f"bad exemplar: {name}")
    subprocess.run([sys.executable, str(root / "scripts/verify_lean.py"), d],
                   cwd=root, env={k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}, check=True)
