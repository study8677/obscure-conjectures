from fractions import Fraction as F
from math import comb
from pathlib import Path
import ast
from host_bounds import rows,cube_params

K2=lambda n,x:F((n-2*x)**2-n,2)
assert [K2(11,x) for x in (0,4,6)]==[55,-1,-5]
assert [K2(9,x) for x in (0,4,6)]==[36,-4,0]
# From 4 A6 >= (3-q)M+8 and 4 A6 <=56-M.
caps={p:int(F(48,p-7)) for p in (9,10,11)}
assert caps=={9:24,10:16,11:12}
# At M=24,p=9, A6=8 and the two appended character sums saturate.
assert 4*8==56-24 and 36+(24-1-8)*(-4)<0
caps[9]=22 # the half-selection population is even
print('Balanced-code caps',sorted(caps.items()))
raw={}
for line in Path('certificates/code-input.txt').read_text().splitlines():
    if not line.startswith('('):continue
    i=line.index(')')+1
    raw[ast.literal_eval(line[:i])]=ast.literal_eval(line[i:].strip())
assert len(raw)==4
for n,d,h,(a,b,c),mult,H in rows:
    D,W,N,delta,T0=cube_params(n,d,h,a,b,c)
    assert c-d==3
    ident=d,h,a,H
    live=[]
    for J,k,counts in raw[ident]:
        p=J//2
        T=T0-F(k,2)
        TH=comb(J-2,2)-(p-1)
        for u in counts:
            if p in caps and 2*(k-u)>caps[p]:
                print(ident,J,u,'EXCLUDED by balance')
                continue
            l=k-u
            R=(k+u)*(p-1)
            E=T-TH-R
            cap=u*(W-(J-2))
            lo=max(0,comb(u,2)-u)
            hi=min(comb(u,2),cap//2)
            bound=max((e+min(u*l,cap-2*e)+comb(l,2) for e in range(lo,hi+1)),default=-1)
            assert E>bound
            print(ident,J,u,'EXCLUDED by full-incidence density',E,bound)
    assert not live
print('All attached components excluded in the four remaining spectra.')
