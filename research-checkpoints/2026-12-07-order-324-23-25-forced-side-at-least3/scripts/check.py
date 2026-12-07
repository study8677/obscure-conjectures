"""Exact packing after imposing two-site-side degree and mode caps."""
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys
P=Path(__file__).resolve().parents[1]
assert 18-4==14 and comb(14,2)>43+23
assert 27-18==9 and 10+1+18>28
with TemporaryDirectory()as tmp:
    exe=Path(tmp)/'pack'
    subprocess.run(['g++','-std=c++17','-O2',str(P/'scripts/pack.cpp'),'-o',str(exe)],check=True)
    options=subprocess.check_output([sys.executable,'-BS',str(P/'scripts/options.py'),'2'])
    n,cost=map(int,subprocess.check_output([str(exe)],input=options).split())
assert cost>12000000
out={'pareto_options':n,'rounded_minimum_cost':cost,'forced_side':3}
assert out==json.loads((P/'certificates/census.json').read_text())
print(out)
print('PASS: some ordinary bipartite host has smaller side at least three')
