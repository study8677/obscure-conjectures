#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
python3 verify_192_17_18_6_partial.py
python3 - > "$t/schlafli" <<'PY'
from e67_centers_187 import gram,roots
from sympy import Matrix
G=gram((2,3,1));V=[r for r in roots(G) if r[5]==1];J={v:i for i,v in enumerate(V)}
U=Matrix(V);M=U*G*U.T
for i in range(27):print(sum(1<<j for j in range(27) if M[i,j]==1))
for a in (0,1,2,3,4,6):
 p=[]
 for v in V:
  w=list(v);w[a]-=sum(int(G[a,j])*v[j] for j in range(7));p.append(J[tuple(w)])
 print(*p)
PY
cmp E7_GRAPH.in "$t/schlafli"
g++ -O3 -std=c++20 e7_slice_192_17_18.cpp -o "$t/slice"
"$t/slice" < "$t/schlafli" > "$t/survivors"
test ! -s "$t/survivors"
echo "PASS: exceptional components excluded for this spectrum."
