#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
for a in spectral_candidates spectrum_by_degree_counts gram_frames verify_cap_fast;do
 g++ -O3 -std=c++17 "$a.cpp" -o "$t/$a"
done
"$t/spectral_candidates" 192 192 > SCREEN_189_194.out
"$t/spectrum_by_degree_counts" 192 192 > "$t/count"
cmp <(grep -E '^(order|survivor)' SCREEN_189_194.out|sort) <(grep -E '^(order|survivor)' "$t/count"|sort)
python3 - <<'PY'
from simple_screen import records,test
from certify_frames import CASES
from pathlib import Path
B=set(Path('LOW_RANK_CASES.list').read_text().split())
A=set(); S=[]
for n,d,e,r,m,h in records():
 c=f'{n}_{d}_{e}_{m[0]}'
 if r[0]==4 and (d,e) in ((33,34),(57,58)):c+='_x4'
 if test(n,d,e,r,m,h) is not None:
  S.append(c);continue
 if m[0]<=3:A.add(c)
 if c in B or c=='192_17_18_4':
  rank,nn,dd,ee,x,y,z,l,hh,scale,F,mh=CASES[c]
  assert (rank,nn,dd,ee,(x,y,z),l,hh)==(m[0],n,d,e,r,n-h,h)
assert len(S)==11 and len(A)==22 and A==B
PY
test "$(python3 parity_192.py)" = 'excluded 17 18 7 4 188 bounds 4 68 188 564'
while read -r c;do
 "$t/gram_frames" "$c" > "GRAM_$c.in"
 python3 certify_frames.py "$c" "GRAM_$c.in" verify "REPLAY_$c.jsonl"
 if grep -q '"OPEN"' "REPLAY_$c.jsonl";then
  python3 verify_tail.py "$c" "GRAM_$c.in" "REPLAY_$c.jsonl" "TAIL_$c.jsonl"
 fi
done < LOW_RANK_CASES.list
c=192_17_18_4
"$t/gram_frames" "$c" > "GRAM_$c.in"
# Rank, class counts, norms, frame scale, minimum high multiplicity.
"$t/verify_cap_fast" 4 100 92 3 19 512 1 "GRAM_$c.in" "CAP_$c.out" > "RED_$c.in"
python3 certify_frames.py "$c" "RED_$c.in" verify "FIN_$c.jsonl"
! grep -q '"OPEN"' "FIN_$c.jsonl"
echo 'PASS: 35 of 47 order-192 spectra excluded.'
