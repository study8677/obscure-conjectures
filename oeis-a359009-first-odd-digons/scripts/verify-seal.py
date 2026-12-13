#!/usr/bin/env python3
"""Check the complete regular-file inventory and SHA-256 of a final stage.

This verifies neither the mathematics nor a peer-review verdict.
"""
import argparse
import hashlib
import os
from pathlib import Path, PurePosixPath
import re
import stat

TOP = frozenset({"README.md", "PROOF.md", "LEAN_MODEL.md", "lean-toolchain"})
DIRS = frozenset({"lean", "scripts", "certificates"})
CERTIFICATES = frozenset({"INTEGER_REPLAY.log", "CAP_BOX_PROPOSALS.json", "crescents.jsonl"})
FORBIDDEN_NAMES = frozenset({".git", ".lake", "__pycache__", ".DS_Store"})
FORBIDDEN_SUFFIXES = (".olean", ".ilean", ".o", ".pyc", ".so", ".dylib", ".exe", ".part")
REQUIRED = TOP | frozenset({
    "lean/lean-toolchain", "lean/MODULES.txt", "lean/AuditAllLocal.lean",
    "lean/A359009Closed.lean", "lean/UnrestrictedFaces235.lean",
    "scripts/verify-exact.sh", "scripts/verify-lean.sh", "scripts/build-resumable.py",
    "scripts/verify-readonly-audit.sh", "scripts/verify-seal.py", "certificates/INTEGER_REPLAY.log",
    "certificates/CAP_BOX_PROPOSALS.json", "certificates/crescents.jsonl",
})
ENTRY = re.compile(r"([a-f0-9]{64})  ([A-Za-z0-9_./-]+)")

def reject(message):
    raise ValueError(message)

def validate_path(name):
    path = PurePosixPath(name)
    if path.as_posix() != name or path.is_absolute() or ".." in path.parts:
        reject(f"Unsafe/noncanonical manifest path: {name}")
    if len(path.parts)==1:
        if name not in TOP:
            reject(f"Unexpected root artifact: {name}")
    elif len(path.parts)!=2 or path.parts[0] not in DIRS:
        reject(f"Unexpected directory category: {name}")
    elif path.parts[0]=="lean":
        if path.name not in {"MODULES.txt","lean-toolchain"} and path.suffix!=".lean":
            reject(f"Expected Lean source: {name}")
    elif path.parts[0]=="scripts":
        if path.suffix not in {".py",".sh",".js",".cpp",".cc",".h",".hpp"}:
            reject(f"Expected verifier source: {name}")
    elif path.name not in CERTIFICATES:
        reject(f"Unexpected certificate artifact: {name}")
    if any(x in FORBIDDEN_NAMES or x.startswith(".scratch_") for x in path.parts):
        reject(f"Forbidden generated/private artifact: {name}")
    if path.name.startswith("codex_review_round") or name.endswith(FORBIDDEN_SUFFIXES):
        reject(f"Forbidden build/draft artifact: {name}")

def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda:f.read(1<<20),b""):
            h.update(chunk)
    return h.hexdigest()

def onwalkerror(error):
    raise error

def verify(stage, with_review_history=False):
    manifest=stage/"SHA256SUMS"
    if manifest.is_symlink() or not manifest.is_file():
        reject("SHA256SUMS must be a regular non-symlink file.")
    records={}
    for line in manifest.read_text(encoding="ascii").splitlines():
        match=ENTRY.fullmatch(line)
        if not match:
            reject("Invalid checksum line.")
        checksum,name=match.groups()
        validate_path(name)
        if name in records:
            reject(f"Duplicate manifest entry: {name}")
        records[name]=checksum
    missing=REQUIRED-records.keys()
    if missing:
        reject("Missing proof-package requirements: "+", ".join(sorted(missing)))
    actual=set()
    manifest_digest=digest(manifest)
    for parent, dirs, files in os.walk(stage, followlinks=False, onerror=onwalkerror):
        parent=Path(parent)
        for d in dirs:
            p=parent/d
            r=p.relative_to(stage)
            if p.is_symlink() or len(r.parts)!=1 or r.name not in DIRS:
                reject(f"Unexpected or aliased directory: {r}")
        for f in files:
            p=parent/f
            if p.is_symlink() or not stat.S_ISREG(p.stat().st_mode):
                reject(f"Not a regular non-symlink file: {p.relative_to(stage)}")
            if p==manifest:
                continue
            r=p.relative_to(stage).as_posix()
            if with_review_history and r=="codex_review.md":
                report=p.read_text()
                round_sections=re.split(r"^## Round [1-9][0-9]*$",report,flags=re.M)
                if len(round_sections)<2 or not round_sections[-1].strip():
                    reject("Missing final review round.")
                final=round_sections[-1].strip()
                if final.splitlines()[0]!=f"Staged manifest SHA-256: `{manifest_digest}`." or \
                   final.splitlines()[-1].strip()!="VERDICT: APPROVED":
                    reject("The review history does not bind final approval to this seal.")
                continue
            validate_path(r)
            actual.add(r)
    if actual!=records.keys():
        reject(f"Unsealed files: {len(actual-records.keys())}; absent files: {len(records.keys()-actual)}.")
    for name,h in records.items():
        if digest(stage/name)!=h:
            reject(f"SHA-256 mismatch: {name}")
    print(f"PASS: {len(records)} regular proof-package files exactly match SHA256SUMS.")
    print("Manifest SHA-256: "+manifest_digest)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stage",type=Path)
    p.add_argument("--with-review-history", action="store_true", help="allow a separate, bound consolidated review history")
    a=p.parse_args()
    try:
        verify(a.stage.resolve(strict=True),a.with_review_history)
    except (OSError,ValueError,UnicodeError) as exc:
        p.exit(5,f"Seal check failed: {exc}\n")
