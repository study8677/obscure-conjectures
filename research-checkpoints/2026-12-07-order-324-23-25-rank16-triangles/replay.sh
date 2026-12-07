#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$PWD
python3 -BS scripts/check.py | diff -u certificates/python.txt -
cd lean
lean --version | grep -F 'version 4.36.0'
lean -DwarningAsError=true RankSixteenTriangleArithmetic.lean | diff -u "$root/certificates/lean.txt" -
