#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$PWD
cd lean
lean --version | grep -F 'version 4.36.0'
lean -DwarningAsError=true RankFour46Arithmetic.lean |
 diff -u "$root/certificates/lean-arithmetic.txt" -
