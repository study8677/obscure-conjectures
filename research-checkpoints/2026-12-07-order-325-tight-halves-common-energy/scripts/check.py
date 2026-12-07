from pathlib import Path
from fractions import Fraction as F
import runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-tight-c6-cross-nonedges'
S=runpy.run_path(str(prior/'scripts/check.py'),run_name='__cross_nonedge_replay__')
I,T,Sigs,sh,R,L,U=(S[x]for x in ('I','T','Sigs','sh','R','L0','U0'))
assert [i for i,j in enumerate(I)if U[i] and any(2 in x[2]for x in Sigs[j])]==[14,15,16,17]
assert -2*6-4*4>-30 and 27-7==20
d=(28*3+28*20-14**2)*F(1,28**2)
assert d==F(4,7)
RR=R-2*F(1,4)/d
assert RR==F(47,168)
assert F(9,28)>RR and F(3,10)>RR
assert F(1,8)/RR-F(7,12)>-F(5,12)
assert [T[I[i]][1][-1]for i in (14,15,16,17)]==[F(1,4),-F(1,4),F(3,7),-F(3,7)]
assert [3-T[I[i]][0]for i in (14,15,16,17)]==[F(7,12)]*2+[F(4,7)]*2
assert all(F(5,4)*(3-T[I[i]][0])<1 for i in (14,15,16,17))
assert 16+3*2==22<28
print('Orthogonal C6 means consume 7/8; four C5 classes need 3/10 > 47/168.')
print('Profiles remaining',len(S['B']['remaining'])-3)
