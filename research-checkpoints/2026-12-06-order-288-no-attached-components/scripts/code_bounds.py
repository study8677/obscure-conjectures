from fractions import Fraction as F
from math import comb
from pathlib import Path
import ast
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(j,x):return sum((-1)**i*C(x,i)*C(11-x,j-i) for i in range(j+1))
assert tuple(K(2,x) for x in (0,4,6))==(55,-1,-5)
assert tuple(K(3,x) for x in (0,4,6))==(165,-11,5)
assert 4*(55,-1,-5)[1]+(165,-11,5)[1]==-15
assert 4*(55,-1,-5)[2]+(165,-11,5)[2]==-15
L=1+F(4*55+165,15)
assert L==F(80,3)
print('Code size is at most',int(L))
def K8(j,x):
    return sum((-1)**i*C(x,i)*C(8-x,j-i) for i in range(j+1))
weights={(1,1):F(4,5),(2,0):F(4,15),(2,1):F(1,5),
         (3,0):F(1,15),(7,1):F(1,5),(8,0):F(1,15),(8,1):F(4,5)}
def val(d,t):
    return sum(q*K8(j,d)*t**m for (j,m),q in weights.items())
pts=set()
for d in range(1,9):
    for a in (0,1):
        t=(F(a)-F(9,4)+F(d,2))/F(3,4)
        if abs(t)<=1:pts.add((d,t))
assert len(pts)==8 and all(val(d,t)<=-1 for d,t in pts)
assert val(0,F(1))==F(77,3)
print('Eight-pair mixed character-residual bound is also',int(1+val(0,F(1))))
lines=Path('certificates/host-input.txt').read_text().splitlines()
for i in range(0,len(lines),2):
    key=ast.literal_eval(lines[i].split('global')[0].strip())
    modes=ast.literal_eval(lines[i+1].split('incidences) ')[1])
    retained=[]
    for J,k,counts in modes:
        ok=[u for u in counts if J not in (16,18,20,22) or 2*(k-u)<=int(L)]
        if ok:retained.append((J,k,ok))
    print(key,retained)
