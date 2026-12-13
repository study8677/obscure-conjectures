#!/usr/bin/env python3
"""Check the v1.3.0 research packages offline. Optionally rebuild in a fresh directory."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = Path(__file__).with_name("v1.3.0.json")
TOOLCHAIN = "+leanprover/lean4:v4.36.0"


def checked_copy(manifest, dest):
    groups = set()
    for rel, digest in manifest["files"].items():
        path = Path(rel)
        if path.is_absolute() or ".." in path.parts or len(path.parts) < 2:
            raise ValueError(f"Invalid package path: {rel}")
        content = (ROOT / rel).read_bytes()
        if hashlib.sha256(content).hexdigest() != digest:
            raise ValueError(f"SHA-256 mismatch: {rel}")
        target = dest / rel
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(content)
        groups.add(path.parts[0])

    if len(groups) != 16:
        raise ValueError(f"Expected 16 v1.3.0 packages, found {len(groups)}")
    for name in sorted(groups):
        log = (dest / name / "codex_review.md").read_text(encoding="utf-8")
        verdicts = re.findall(r"VERDICT:\s*([A-Z_]+)", log)
        if not verdicts or verdicts[-1] != "APPROVED":
            raise ValueError(f"{name}: missing final Codex approval in the archived log")
    return groups


def replay(folder):
    # Only compile files from the checked copy. Local build caches are excluded.
    location = folder / "lean" if folder.name == "quantum-trine-discrimination-bound" else folder
    if (location / "lakefile.toml").is_file():
        subprocess.run(["lake", TOOLCHAIN, "build"], cwd=location, check=True)
        return
    sources = sorted((folder / "lean").glob("*.lean"))
    if not sources:
        raise ValueError(f"No standalone Lean sources for {folder.name}")
    for source in sources:
        subprocess.run(["lean", TOOLCHAIN, "-DwarningAsError=true", str(source)], cwd=folder, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", metavar="NAME", help="Exact archived folder name or 'all' (requires Elan)")
    parser.add_argument("--list", action="store_true", help="Show release membership of each package")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory(prefix="lean-archive-") as tmp:
        dest = Path(tmp)
        groups = checked_copy(manifest, dest)
        present = {p.parent.name for p in ROOT.glob("*/README.md")
                   if (p.parent / "PROOF.md").exists() or (p.parent / "DISPROOF.md").exists()}
        additional = present - groups
        print(f"{manifest['release']} ({manifest['commit'][:12]}): {len(groups)} packages, "
              f"{len(manifest['files'])} file hashes match. {len(additional)} other package directories.")
        if args.list:
            for name in sorted(groups):
                print("v1.3.0  ", name)
            for name in sorted(additional):
                print("unlisted", name)
        if not args.lean:
            print("File integrity only. No Lean commands were run.")
            return
        if args.lean != "all" and args.lean not in groups:
            parser.error("Choose a v1.3.0 folder from --list, or 'all'.")
        selected = sorted(groups) if args.lean == "all" else [args.lean]
        for name in selected:
            print(f"Checking {name}", flush=True)
            replay(dest / name)
        print(f"Lean replay passed for {len(selected)} archived package(s).")


if __name__ == "__main__":
    main()
