#!/usr/bin/env python3
"""Unit and negative-case tests for tools/verify_release.py and v1.3.0 manifest integrity."""

import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = Path(__file__).resolve().parent
VERIFY_SCRIPT = TOOLS_DIR / "verify_release.py"
MANIFEST_PATH = TOOLS_DIR / "v1.3.0.json"
V130_COMMIT = "82d5c527d0175dc42acdf87b186da31673071e95"


def load_verify_module():
    spec = importlib.util.spec_from_file_location("verify_release", VERIFY_SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def build_synthetic_repo(base_dir: Path, pkg_count: int = 16, verdict: str = "VERDICT: APPROVED\n"):
    """Create a synthetic 16-package repository tree and matching manifest in a temp directory."""
    files = {}
    for i in range(pkg_count):
        pkg = f"pkg-{i:02d}"
        pkg_dir = base_dir / pkg
        (pkg_dir / "lean").mkdir(parents=True, exist_ok=True)
        readme = pkg_dir / "README.md"
        proof = pkg_dir / "PROOF.md"
        review = pkg_dir / "codex_review.md"
        lean_src = pkg_dir / "lean" / "Proof.lean"

        readme.write_bytes(f"# {pkg}\n".encode("utf-8"))
        proof.write_bytes(b"Proof body.\n")
        review.write_bytes(verdict.encode("utf-8"))
        lean_src.write_bytes(b"theorem trivial_ok : True := trivial\n")

        for f in (readme, proof, review, lean_src):
            rel = f.relative_to(base_dir).as_posix()
            files[rel] = hashlib.sha256(f.read_bytes()).hexdigest()

    manifest = {
        "release": "v1.3.0",
        "commit": V130_COMMIT,
        "files": files,
    }
    return manifest


class VerifyReleaseTests(unittest.TestCase):
    def test_real_manifest_list_passes_and_excludes_prerelease(self):
        proc = subprocess.run(
            [sys.executable, str(VERIFY_SCRIPT), "--list"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("v1.3.0 (82d5c527d017): 16 packages, 136 file hashes match.", proc.stdout)
        self.assertIn("unlisted awgn-orthoplex-seventeenth-diagonal", proc.stdout)
        self.assertNotIn("v1.3.0   awgn-orthoplex-seventeenth-diagonal", proc.stdout)

    def test_rejects_unlisted_prerelease_package_for_lean(self):
        proc = subprocess.run(
            [sys.executable, str(VERIFY_SCRIPT), "--lean", "awgn-orthoplex-seventeenth-diagonal"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("Choose a v1.3.0 folder from --list, or 'all'.", proc.stderr)

    def test_v130_packages_match_fixed_release_commit(self):
        has_commit = subprocess.run(
            ["git", "cat-file", "-e", f"{V130_COMMIT}^{{commit}}"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
        )
        if has_commit.returncode != 0:
            self.skipTest(f"Commit {V130_COMMIT} not present in shallow clone")
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        packages = sorted({Path(rel).parts[0] for rel in manifest["files"]})
        diff = subprocess.run(
            ["git", "diff", "--name-only", V130_COMMIT, "HEAD", "--", *packages],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertEqual(
            diff.stdout.strip(),
            "",
            f"Archived v1.3.0 directories diverged from {V130_COMMIT}: {diff.stdout}",
        )

    def test_negative_tampered_file_hash(self):
        mod = load_verify_module()
        with tempfile.TemporaryDirectory() as src, tempfile.TemporaryDirectory() as dst:
            src_root = Path(src)
            manifest = build_synthetic_repo(src_root)
            (src_root / "pkg-00" / "PROOF.md").write_bytes(b"Tampered proof!\n")
            old_root = mod.ROOT
            try:
                mod.ROOT = src_root
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch: pkg-00/PROOF.md"):
                    mod.checked_copy(manifest, Path(dst))
            finally:
                mod.ROOT = old_root

    def test_negative_missing_codex_approval(self):
        mod = load_verify_module()
        with tempfile.TemporaryDirectory() as src, tempfile.TemporaryDirectory() as dst:
            src_root = Path(src)
            manifest = build_synthetic_repo(src_root)
            review_path = src_root / "pkg-01" / "codex_review.md"
            review_path.write_bytes(b"VERDICT: PENDING\n")
            manifest["files"]["pkg-01/codex_review.md"] = hashlib.sha256(
                review_path.read_bytes()
            ).hexdigest()
            old_root = mod.ROOT
            try:
                mod.ROOT = src_root
                with self.assertRaisesRegex(ValueError, "pkg-01: missing final Codex approval"):
                    mod.checked_copy(manifest, Path(dst))
            finally:
                mod.ROOT = old_root

    def test_negative_revoked_final_verdict(self):
        mod = load_verify_module()
        with tempfile.TemporaryDirectory() as src, tempfile.TemporaryDirectory() as dst:
            src_root = Path(src)
            manifest = build_synthetic_repo(src_root)
            review_path = src_root / "pkg-02" / "codex_review.md"
            review_path.write_bytes(b"VERDICT: APPROVED\nVERDICT: REJECTED\n")
            manifest["files"]["pkg-02/codex_review.md"] = hashlib.sha256(
                review_path.read_bytes()
            ).hexdigest()
            old_root = mod.ROOT
            try:
                mod.ROOT = src_root
                with self.assertRaisesRegex(ValueError, "pkg-02: missing final Codex approval"):
                    mod.checked_copy(manifest, Path(dst))
            finally:
                mod.ROOT = old_root

    def test_negative_wrong_package_count(self):
        mod = load_verify_module()
        with tempfile.TemporaryDirectory() as src, tempfile.TemporaryDirectory() as dst:
            src_root = Path(src)
            manifest = build_synthetic_repo(src_root, pkg_count=15)
            old_root = mod.ROOT
            try:
                mod.ROOT = src_root
                with self.assertRaisesRegex(ValueError, "Expected 16 v1.3.0 packages, found 15"):
                    mod.checked_copy(manifest, Path(dst))
            finally:
                mod.ROOT = old_root

    def test_negative_path_traversal(self):
        mod = load_verify_module()
        with tempfile.TemporaryDirectory() as src, tempfile.TemporaryDirectory() as dst:
            src_root = Path(src)
            manifest = build_synthetic_repo(src_root)
            for bad_rel in ("pkg-00/../evil.txt", "/etc/passwd", "top_level_only.txt"):
                bad_manifest = {
                    "release": "v1.3.0",
                    "commit": V130_COMMIT,
                    "files": {bad_rel: "0" * 64, **manifest["files"]},
                }
                old_root = mod.ROOT
                try:
                    mod.ROOT = src_root
                    with self.assertRaisesRegex(ValueError, "Invalid package path"):
                        mod.checked_copy(bad_manifest, Path(dst))
                finally:
                    mod.ROOT = old_root

    def test_negative_missing_file(self):
        mod = load_verify_module()
        with tempfile.TemporaryDirectory() as src, tempfile.TemporaryDirectory() as dst:
            src_root = Path(src)
            manifest = build_synthetic_repo(src_root)
            (src_root / "pkg-03" / "README.md").unlink()
            old_root = mod.ROOT
            try:
                mod.ROOT = src_root
                with self.assertRaises(FileNotFoundError):
                    mod.checked_copy(manifest, Path(dst))
            finally:
                mod.ROOT = old_root

    def test_negative_empty_lean_directory(self):
        mod = load_verify_module()
        with tempfile.TemporaryDirectory() as tmp:
            pkg_dir = Path(tmp) / "pkg-empty"
            (pkg_dir / "lean").mkdir(parents=True)
            with self.assertRaisesRegex(ValueError, "No standalone Lean sources for pkg-empty"):
                mod.replay(pkg_dir)

    def test_negative_lean_sorry_rejected(self):
        if shutil.which("lean") is None:
            self.skipTest("lean executable not installed")
        mod = load_verify_module()
        ver = subprocess.run(
            ["lean", mod.TOOLCHAIN, "--version"],
            capture_output=True,
            text=True,
            check=False,
        )
        if ver.returncode != 0:
            self.skipTest(f"Pinned Lean toolchain {mod.TOOLCHAIN} unavailable")
        with tempfile.TemporaryDirectory() as tmp:
            pkg_dir = Path(tmp) / "pkg-sorry"
            (pkg_dir / "lean").mkdir(parents=True)
            (pkg_dir / "lean" / "Bad.lean").write_text(
                "theorem bad_sorry : False := by sorry\n",
                encoding="utf-8",
            )
            with self.assertRaises(subprocess.CalledProcessError):
                mod.replay(pkg_dir)

    def test_conjecture_index_accounts_for_all_directories(self):
        index_path = REPO_ROOT / "CONJECTURE_INDEX.md"
        self.assertTrue(index_path.is_file(), "CONJECTURE_INDEX.md missing")
        text = index_path.read_text(encoding="utf-8")
        sec1, _, rest = text.partition("## 2. Post-`v1.3.0`")
        sec2, _, _ = rest.partition("## 3. Verified Public Adoption")
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        v130_dirs = {Path(rel).parts[0] for rel in manifest["files"]}
        all_dirs = {
            p.name
            for p in REPO_ROOT.iterdir()
            if p.is_dir() and not p.name.startswith(".") and p.name != "tools"
        }
        prerelease_dirs = all_dirs - v130_dirs
        self.assertEqual(len(v130_dirs), 16)
        self.assertEqual(len(prerelease_dirs), 23)
        for d in sorted(v130_dirs):
            self.assertIn(f"`{d}`", sec1, f"{d} missing from v1.3.0 section of CONJECTURE_INDEX.md")
            self.assertNotIn(f"`{d}`", sec2, f"{d} should not be in pre-release section")
        for d in sorted(prerelease_dirs):
            self.assertIn(f"`{d}`", sec2, f"{d} missing from pre-release section of CONJECTURE_INDEX.md")
            self.assertNotIn(f"`{d}`", sec1, f"{d} must not be in v1.3.0 section")


if __name__ == "__main__":
    unittest.main()
