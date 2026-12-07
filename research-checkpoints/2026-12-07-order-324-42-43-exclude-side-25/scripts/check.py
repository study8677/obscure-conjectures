"""Replay the exact parity and simultaneous X/Y contrast screen."""
from fractions import Fraction as F
from itertools import combinations_with_replacement,permutations,product
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,runpy
root=Path(__file__).resolve().parents[1]
prev=root.parent/'2026-12-07-order-324-42-43-two-distance-cut'
Q=runpy.run_path(str(prev/'scripts/check.py'),run_name='__two_distance_replay__')
assert Q['rows']==[[23,115,14],[23,115,15],[25,119,14],[25,121,14],[25,123,14],[25,125,14]]
slots=[i for i in range(1,32)if i.bit_count()%2==0]
expected={0:[()],2:[],4:[(3,3)],6:[(3,5,6)]}
for deficit,want in expected.items():
    canon=set()
    for n in range(deficit//2+1):
        for vec in combinations_with_replacement(slots,n):
            if sum(v.bit_count()for v in vec)!=deficit:continue
            if any(sum((v>>i)&1 for v in vec)%2 for i in range(5)):continue
            assert all(v.bit_count()==2 for v in vec)
            canon.add(min(tuple(sorted(sum(1<<p[i]for i in range(5)if v>>i&1)for v in vec))
                          for p in permutations(range(5))))
    assert sorted(canon)==want
for s in (23,25):
    q=F(4,s+5);c=1-F(10,s+5);D=F(36,5)-F(5*s,s+5)
    R=D-c*c/q
    if R>=0:
        for a,b in product((0,1),repeat=2):
            m=F(a+b,2);d=F(a-b,2)
            assert (1+m*c/q)**2>R*(2-m*m/q-d*d)
with TemporaryDirectory()as path:
    exe=Path(path)/'mark_rank'
    subprocess.run(['g++','-O3','-std=c++17',str(root/'scripts/mark_rank.cpp'),'-o',str(exe)],check=True)
    out=subprocess.check_output([str(exe)],text=True)
assert out==(root/'certificates/rank-scan.txt').read_text()
print(out,end='')
print('PASS: all larger-side-25 hosts excluded; only the K5,23 host remains')
