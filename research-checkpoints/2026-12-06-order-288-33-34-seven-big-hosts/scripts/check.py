from fractions import Fraction as F
from math import comb
from pathlib import Path
import ast
M=next(t for t in Path('certificates/modes.txt').read_text().splitlines() if t.startswith('(288, 33, 34,') and 'bipartite only 1 ' in t)
M=ast.literal_eval(M.rsplit(' modes ',1)[1])
A4=[(B,k) for k,A,B,t in M if A==4]
assert A4==[(12,20),(10,22),(8,24)]
assert all(B%2==A%2 for k,A,B,t in M if A<=4)
j,w,k=4,8,24
gain=0
for pd,(A,B) in enumerate(((j,w),(w,j))):
    for h in range(1,A+1-pd):
        eta=F(h)-F(h*h,12); support=h*B
        excess=support*(B+h-2-8)
        if eta<=3 and excess>0:
            gain+=comb(A,h)*min(1 if support>20 else 180,int(F(2)/(eta-1)) if eta>1 else 180)*excess
need=lambda B,k:2*(405-3-comb(B-1,2))-23*k
assert (need(8,24)-8*24)*32>gain
print('K4,8 aggregate gain:', (need(8,24)-8*24)*32, 'required;', gain, 'at most.')
for B,k in ((8,24),(10,22)):
    upper=k*B+3
    assert upper<need(B,k)
    print(f'(4,{B}) other bases:',need(B,k),'required;',upper,'at most.')
upper=20*11+3*(2+2)
assert upper<need(12,20)
print('(4,12):',need(12,20),'required;',upper,'at most.')
assert F(2)-F(18,19)>1 and F(2)-F(9,16)>1
assert all(3*F(9,n)+6*(1-(2-F(9,n)))<0 for n in range(16,19))
assert 4-F(32,13)>1 and 3-F(12,13)>F(3,2)
print('No degree-four small hosts remain; no weight-eight hosts remain.')
from itertools import combinations_with_replacement
spectrum=[J for J in combinations_with_replacement(sorted({B for k,A,B,t in M if A<4}),7) if sum(J)==108]
assert len(spectrum)==5
print('Seven big hosts; degree lists:',spectrum)
