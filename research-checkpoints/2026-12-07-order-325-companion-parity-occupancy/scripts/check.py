from pathlib import Path
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json,sys,runpy
base=Path(__file__).resolve().parents[1]
old=base.parent/'2026-12-07-order-325-one-heavy-star-occupancy'
S=runpy.run_path(str(old/'scripts/check.py'),run_name='__heavy_star_replay__')
z=json.loads((base/'certificate.json').read_text());key=z['profile']
assert key==S['key']
R=S['R']-F(4,7)
assert R==F(31,42)
I,T,sigs,sh=(S[n]for n in ('I','T','S','sh'))
U=S['U0']
assert [i for i,j in enumerate(I)if U[i] and any(2 in s[-1]for s in sigs[j])]==list(range(23,29))
data={13:(F(97,84),-F(1,84)),32:(F(1,3),0),
      23:(F(7,12),F(5,12)),24:(F(7,12),-F(5,12)),
      25:(F(7,12),F(1,4)),26:(F(7,12),-F(1,4)),
      27:(F(4,7),F(3,7)),28:(F(4,7),-F(3,7))}
for i,(d,x) in data.items():
    q,a,_=T[I[i]]
    assert 3-q==d and a[-1]==x
assert sigs[I[13]]=={((0,),(1,),(13,0),(0,0))}
assert sigs[I[32]]=={((-4,),(0,),(0,0),(0,0))}
assert [i for i,j in enumerate(I)if U[i] and any(2 in x[-1]for x in sigs[j])]==list(range(23,29))
assert all(str(i) in S['P0'] and S['P0'][str(i)][0]==[i,'up',0] for i in (13,32))
assert F(97,84)-F(4,7)==F(7,12) and -F(1,84)-F(4,7)==-F(7,12)
assert all(F(7,12)+c>R for c in (F(25,84),F(9,28),F(3,16)))
assert F(1,8)/R-F(7,12)>-F(5,12)
assert F(7,12)-F(1,3)==F(1,4) and F(1,12)-F(1,3)==-F(1,4)

def psd(A):
    A=[list(v)for v in A]
    for k,row in enumerate(A):
        d=row[k]
        if d<0:return False
        if not d:
            if any(A[j][k]for j in range(k+1,len(A))):return False
        else:
            for i in range(k+1,len(A)):
                for j in range(k+1,len(A)):A[i][j]-=A[i][k]*A[j][k]/d
    return True

Ds=(F(7,12),F(7,12),F(4,7))
Xs=(F(1,4),F(5,12),F(3,7))
Bs=(F(1,12),F(1,12),F(1,14))
def anchored(v):
    A=[[Ds[i] if i==j and g==h and p==q else F(1,2) if g==h and p==q else Bs[i] if i==j else F(0)
        for h,q,j in v]for g,p,i in v]
    for row,(_,_,i)in zip(A,v,strict=True):row.append(Xs[i])
    A.append([*(Xs[i]for _,_,i in v),R])
    t32=[F(1,3)if j==0 else F(0)for _,_,j in v]+[F(0)]
    for row,x in zip(A,t32,strict=True):row.append(x)
    A.append([*t32,F(1,3)])
    t13=[(F(0),F(1,12),-F(1,14))[j]for _,_,j in v]+[-F(1,84),F(0)]
    for row,x in zip(A,t13,strict=True):row.append(x)
    A.append([*t13,F(97,84)])
    return A

CAP=(22,16,16)
patterns=[p for p in combinations_with_replacement(range(8),2)if sum(CAP[i]for m in p for i in range(3)if m>>i&1)>=28]
total=k=neg=0;ok=[]
for a,b in combinations_with_replacement(patterns,2):
    total+=1
    if sum(m&1 for m in (*a,*b))>1:k+=1;continue
    v=[(g,p,i)for g,seq in enumerate((a,b))for p,m in enumerate(seq)for i in range(3)if m>>i&1]
    if psd(anchored(v)):ok.append([*a,*b])
    else:neg+=1
assert (total,k,neg)==(z['candidate_patterns'],z['rejected_by_k_classes'],z['rejected_by_gram'])
assert ok==[z['remaining_pattern']]==[[0,6,0,6]]
assert max(16,11+2+2)==16<28
print(total,'patterns, unique PSD possibility',ok,'then 16 < 28')
print('Profiles remaining',len(S['S0']['remaining'])-4)
