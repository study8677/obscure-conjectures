#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
c++ -O3 -std=c++17 scripts/filter.cpp -o "$t/filter"
cat > "$t/run-one" <<'RUN'
#!/usr/bin/env bash
set -euo pipefail
cd "$1"
v=$2
./gram 320-43-45-a1-H146 3 4 "$v" "$v" 2>"$v.gram" |
  ./filter 43 45 1 40 48 146 2>"$v.filt" >"$v.residual"
test ! -s "$v.residual"
n=$(awk '{print $NF}' "$v.gram")
test "$n" -eq "$(awk '$1=="scalar"{x=$2}END{print x+0}' "$v.filt")"
printf '%s %s 0\n' "$v" "$n" >"$v.out"
RUN
seq -6 21 | xargs -P 8 -I '@' bash "$t/run-one" "$t" '@'
{ echo 'first-entry bases residual'; for v in $(seq -6 21); do cat "$t/$v.out"; done; } > "$t/report"
awk 'NR>1{s+=$2}END{print "total",s,0; if(s!=466502)exit 1}' "$t/report" >> "$t/report"
cmp certificates/replay.txt "$t/report"
cat "$t/report"
