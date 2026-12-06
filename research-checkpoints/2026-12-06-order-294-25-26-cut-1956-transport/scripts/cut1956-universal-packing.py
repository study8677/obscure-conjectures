from pathlib import Path
from runpy import run_path
bounds=run_path(str(Path(__file__).with_name('cut1960-generic-packing.py')))['bounds']
C=1956
M=(376156-189*C)//56
B=(C-16*122)//2
Q=(M+B)//3
assert (M,B,Q)==(115,2,39)
D={q:{g:r for g,r in bounds(C,q).items()if r<=85}for q in range(Q+1)}
D={q:g for q,g in D.items()if g}
assert D=={0:{60:69},22:{60:84},24:{72:66},26:{73:76}}
print(C,Q,sorted(D.items()))
