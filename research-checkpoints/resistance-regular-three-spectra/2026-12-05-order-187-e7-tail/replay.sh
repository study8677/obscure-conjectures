#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONPATH="../2026-12-05-order-180-186/replay"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
python3 - > "$d/graph.in" <<'PY'
from e67_centers_187 import gram,roots
from sympy import Matrix
G=gram((2,3,1))
V=[r for r in roots(G) if r[5]==1]
J={v:i for i,v in enumerate(V)}
U=Matrix(V);M=U*G*U.T
for i in range(27):print(sum(1<<j for j in range(27) if M[i,j]==1))
for a in (0,1,2,3,4,6):
 P=[]
 for v in V:
  y=list(v);y[a]-=sum(int(G[a,j])*v[j] for j in range(7))
  P.append(J[tuple(y)])
 print(*P)
PY
cmp E7_GRAPH.in "$d/graph.in"
g++ -O3 -std=c++20 e7_slice_orbits.cpp -o "$d/orbits"
"$d/orbits" < "$d/graph.in" > "$d/shapes.out"
cmp E7_SHAPES.out "$d/shapes.out"
python3 e7_projection_tri187.py verify E7_PROJECTED_TRI.jsonl
python3 e7_residual_tri187.py verify E7_RESIDUAL_TRI_CERTS.jsonl
python3 e7_edges187.py verify E7_EDGES_CERTS.jsonl
python3 - <<'PY'
import json
def rows(p):
 with open(p) as f:return list(map(json.loads,f))
A=rows('E7_PROJECTED_TRI.jsonl');B=rows('E7_RESIDUAL_TRI_CERTS.jsonl');C=rows('E7_EDGES_CERTS.jsonl')
assert len(A)==20 and sum(r[-1] is None for r in A)==5
assert len(B)==len(C)==5
assert [r[:2] for r in C if r[-1] is None]==[[18,1572860]]
print('PASS: 19 of 20 E7 representatives excluded; mask 1572860 remains.')
PY
