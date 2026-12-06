#!/bin/sh
set -eu
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
for rec in h24:300-27-28-6-24 h44:300-21-22-5-44; do
  n=${rec%:*}; key=${rec#*:}
  "$t/gram" "$key" 0 4 -100000 100000 -100000 100000 -100000 100000 >"$t/$n.raw" 2>"$t/$n.txt"
  diff -u certificates/"$n".txt "$t/$n.txt"
  test "$(sha256sum "$t/$n.raw" | cut -d ' ' -f 1)" = "$(cat certificates/"$n".sha256)"
  cat "$t/$n.txt"
done
