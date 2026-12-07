from pathlib import Path
from itertools import combinations_with_replacement
import json
from pair_model import model
from possible_pair import pair
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
cert=json.loads((Path(__file__).resolve().parents[1]/'certificate.json').read_text())
assert set(cert)=={'3,9,1,0,1,3','4,8,0,0,0,4'}
stat=[]
for key,root in cert.items():
    c=tuple(map(int,key.split(',')))
    B,r,d,T,S,sh,R=model(c)
    N=len(B)
    K=[]
    for Z in S:
        vals={sum(x*(j if i==1 or x>0 else -i)
                  for (i,j,_),row in zip(sh,z,strict=True)for x in row)
              for z in Z}
        assert len(vals)==1
        K.append(vals.pop())
    bd={(i,j):pair(R,sh,T[i],T[j],S[i],S[j])
        for i,j in combinations_with_replacement(range(N),2)}
    bad={e for e,z in bd.items()if not z}
    yes=[{j for j in range(N)if 1 in bd[min(i,j),max(i,j)]}for i in range(N)]
    forced=[{j for j in yes[i]if 0 not in bd[min(i,j),max(i,j)]}for i in range(N)]
    steps=[0,0,0]
    def check(z,lo,up):
        assert all(0<=a<=b<=241 for a,b in zip(lo,up,strict=True))
        if z[0]=='conflict':
            _,i,j,left,right=z
            assert (i,j)in bad and i<j and up[i] and up[j] and lo[i]==lo[j]==0
            steps[0]+=1
            u=up[:];u[i]=0; check(left,lo,u)
            u=up[:];u[j]=0; check(right,lo,u)
        elif z[0]=='present':
            _,i,left,right=z
            assert lo[i]==0 and up[i]>0
            steps[1]+=1
            u=up[:];u[i]=0;check(left,lo,u)
            l=lo[:];l[i]=1;check(right,l,up)
        else:
            assert z[0]=='leaf' and len(z)==2
            steps[2]+=1
            I=[i for i in range(N)if up[i]>0]
            L=[({i},1,lo[i])for i in I if lo[i]]+[({i},-1,-up[i])for i in I if up[i]<241]
            for i in I:
                if lo[i]>=1:
                    L.extend(((yes[i],1,36-K[i]+int(i in yes[i])),
                              (forced[i],-1,-36+K[i]-int(i in forced[i]))))
            b=(*r,*(x for _,_,x in L))
            w=[0]*len(b);seen=set()
            for i,x in z[1]:
                assert 0<=i<len(b) and i not in seen and type(x) is int
                seen.add(i);w[i]=x
            assert all(x>=0 for x in w[d:])
            for i in I:
                v=(*B[i],*(a*int(i in s)for s,a,_ in L))
                assert dot(w,v)<=0
            assert dot(w,b)>0
    check(root,[0]*N,[1 if (i,i)in bad else 241 for i in range(N)])
    stat.append(tuple(steps))
    print(key,N,len(bad),'conflicts, then split/activation/leaf counts',*steps)
assert stat==[(11,1,13),(2,5,8)]
print('remaining overlays from one complete bipartite base and ordinary stars',0)
