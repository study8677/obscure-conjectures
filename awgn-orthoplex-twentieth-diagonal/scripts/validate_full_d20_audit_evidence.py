#!/usr/bin/env python3
"""Validate and summarize a completed D20 exact-source audit transcript.

This script checks recorded evidence and its source-manifest binding. It does
not run Lean, authenticate external caches, or replace the cold verifier.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = "AuditTwentiethPaper"
EXPECTED_LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MODULE = r"[a-zA-Z][a-zA-Z0-9_]*"


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def digest(blob: bytes) -> str:
    return hashlib.sha256(blob).hexdigest()


def derive(manifest: bytes, transcript: bytes) -> dict:
    pinned_text = manifest.decode().splitlines()
    modules = set()
    for line in pinned_text:
        pair = re.fullmatch(rf"[a-f0-9]{{64}}  ({MODULE})[.]lean", line)
        require(pair is not None, "invalid record in source SHA-256 manifest")
        module = pair.group(1)
        require(module not in modules, f"duplicate pinned source {module}")
        modules.add(module)
    require(ROOT in modules, "the Lean audit root is not in the source pins")
    events = transcript.decode().splitlines()
    complete = f"OVERLAY BUILD COMPLETE: {ROOT}"
    require(bool(events) and events[-1] == complete and events.count(complete) == 1,
            "no completed paper-root audit")
    require(not any(row.startswith("FAIL ") for row in events),
            "the transcript contains failed Lean modules")
    layout = re.fullmatch(rf"{ROOT}: ([0-9]+) total modules; ([0-9]+) archived or local reusable objects; ([0-9]+) strict recompiles[.]", events[0])
    require(layout is not None, "the transcript is not for the expected paper audit root")
    total, reused, fresh = map(int, layout.groups())
    require(len(modules) == total and total == reused + fresh and fresh >= 1,
            "transcript and pin manifest disagree on module counts")
    require(events.count(f"Paper source manifest SHA256: {digest(manifest)}") == 1,
            "the completed transcript is not bound to the supplied source manifest")
    compiler = [row.removeprefix("Compiler: ") for row in events if row.startswith("Compiler: ")]
    require(len(compiler) == 1 and "version 4.36.0," in compiler[0]
            and f"commit {EXPECTED_LEAN}," in compiler[0],
            "unexpected Lean toolchain in transcript")
    require(events.count(f"Exact fingerprint on {reused} chosen archived objects before checking all transitive dependencies.") == 1,
            "missing exact archive candidate count")
    require(events[-2] == f"Transitively exact loaded outputs: {total}; {fresh} new stamps; requested root exact: True.",
            "the audit has no all-transitive-source-exact success marker")
    passes = []
    root_report = []
    for row in events:
        if row.startswith("PASS "):
            m = re.fullmatch(rf"PASS ({MODULE}) (.*)", row)
            require(m is not None, "malformed compiler PASS record")
            passes.append(m.group(1))
            if m.group(1) == ROOT:
                root_report.append(re.fullmatch(
                    r"audited ([1-9][0-9]*) declarations in ([1-9][0-9]*) project modules", m.group(2)))
    require(len(passes) == len(set(passes)) == fresh and set(passes) <= modules,
            "fresh compiler PASS records do not match the scope")
    require(len(root_report) == 1 and root_report[0] is not None,
            "missing nonempty unique paper-level recursive declaration census")
    decls, audited_mods = map(int, root_report[0].groups())
    require(audited_mods <= total and audited_mods <= decls,
            "recursive declaration census is inconsistent")
    return {
        "scope": "Completed source-exact Lean audit transcript; this verifier does not run Lean.",
        "root": ROOT,
        "source_manifest_sha256": digest(manifest),
        "transcript_sha256": digest(transcript),
        "lean_toolchain": compiler[0],
        "source_modules": total,
        "source_exact_reused_outputs": reused,
        "fresh_strictly_compiled_modules": fresh,
        "recursively_audited_project_declarations": decls,
        "project_modules_with_audited_declarations": audited_mods,
    }


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("manifest", type=Path)
    p.add_argument("transcript", type=Path)
    p.add_argument("--check-certificate", type=Path)
    a = p.parse_args()
    result = derive(a.manifest.read_bytes(), a.transcript.read_bytes())
    if a.check_certificate:
        require(json.loads(a.check_certificate.read_text()) == result,
                "published certificate does not match the pinned transcript")
        print("PASS: the saved D20 full audit certificate matches its transcript and manifest")
    else:
        print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as e:
        sys.exit(f"REJECTED: {e}")
