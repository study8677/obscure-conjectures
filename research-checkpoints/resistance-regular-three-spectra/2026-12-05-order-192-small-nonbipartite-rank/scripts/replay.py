from itertools import combinations
n=10
K=set(combinations(range(n),2))
def cycle(vs):
 return {tuple(sorted((a,b))) for a,b in zip(vs,vs[1:]+vs[:1])}
def partitions(n,a=3):
 yield ()
 for k in range(a,n+1):
  for r in partitions(n-k,k):yield (k,*r)
def base_graphs():
 for ps in partitions(10):
  omit=set();end=0
  for k in ps:
   omit|=cycle(list(range(end,end+k)));end+=k
  yield ('odd_complement_cycles',ps), K-omit
 for cyc in (0,3,4):
  a=K-set(combinations(range(5,10),2))
  if cyc:a|=cycle(list(range(5,5+cyc)))
  yield ('odd_degree_five',cyc),a
 for x in range(5):
  a=set(combinations(range(x),2));end=x
  for i in range(x):
   for _ in range(4-x):
    a.add((i,end));end+=1
  if (n-end)%2:continue
  for i in range(end,n,2):a.add((i,i+1))
  yield ('even_complement_central_count',x),K-a
def hs(E):
 C=[]
 for mask in range(1<<n):
  neg={i for i in range(n) if mask>>i&1}
  P=n-len(neg)
  if (7-P)**2>11:continue
  if any(a in neg and b in neg for a,b in E):continue
  high=sum(a not in neg and b not in neg for a,b in E)
  if high>20:continue
  C.append((mask,P,high))
 return C
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from sys import argv
import json

def compatible(h,j):
    A,P,_=h;B,Q,_=j
    d=(A^B).bit_count()
    if (P-Q)%2:return d in (3,5)
    if abs(7-P)!=abs(7-Q):return False
    if d==4:return True
    if P==Q==7:return d in (2,6)
    return (d==2 and P!=Q) or (d==6 and P==Q)
def subsets(H):
    def go(J,b):
        if J:yield J
        for k in b:
            yield from go(J+[k],[v for v in b if v>k and compatible(H[k],H[v])])
    yield from go([],list(range(len(H))))
def psd_rank_at_most(M,r):
    M=[[F(x)for x in row]for row in M]
    for i in range(len(M)):
        j=next((j for j in range(i,len(M)) if M[j][j]),None)
        if j is None:
            return all(M[j][k]==0 for j in range(i,len(M)) for k in range(i,len(M)))
        M[i],M[j]=M[j],M[i]
        for row in M:row[i],row[j]=row[j],row[i]
        if M[i][i]<0 or i>=r:return False
        for j in range(i+1,len(M)):
            for k in range(i+1,len(M)):
                M[j][k]-=M[j][i]*M[i][k]/M[i][i]
    return True

def calc():
    allint=[]
    for v in range(8,13):
        t=max(F(1,a)+F(1,b) for a in range(15-v,v)
              for b in range(15-v,v) if a+b>=14)
        upper=49+9*(v-1)-16/t
        assert 49*v>5*upper
        allint.append([v,str(t),str(upper)])
    # Orders eight and nine (the only order-nine half projection is the
    # negative triple of K9 minus a triangle).
    assert 7*6//2>20
    assert 6*5//2+6>20
    assert F(9,4)-F(3,4)>1
    trials=[]
    for tag,E in base_graphs():
        H=hs(E);tested=0;trace_skip=0;rank_test=0
        for ks in subsets(H):
            tested+=1
            hh=[H[k][0] for k in ks];T=len(hh)
            if T%2:continue
            diag=[14-T+4*sum(m>>i&1 for m in hh) for i in range(n)]
            if min(diag)<0:continue
            fixed=[];free=[]
            for i,j in sorted(K):
                edge=(i,j) in E
                a=4*edge-2+sum((1 if m>>i&1 else -1)*(1 if m>>j&1 else -1) for m in hh)
                fixed.append((i,j,a))
                if not edge and all(not (m>>i&1 and m>>j&1) for m in hh):free.append((i,j,a))
            ff={(i,j) for i,j,a in free}
            upper=sum(x*x for x in diag)+2*sum(
                max(a*a,(a+8)**2) if (i,j) in ff else a*a for i,j,a in fixed)
            if sum(diag)**2>5*upper:
                trace_skip+=1
                continue
            assert len(free)<=1
            for v in product(range(3),repeat=len(free)):
                M=[[d if i==j else 0 for j,d in enumerate(diag)] for i in range(n)]
                for i,j,a in fixed:M[i][j]=M[j][i]=a
                for (i,j,a),x in zip(free,v):M[i][j]=M[j][i]=a+4*x
                rank_test+=1
                assert not psd_rank_at_most(M,5)
        trials.append(dict(tag=tag,edges=len(E),half_candidates=len(H),
                           half_cliques=tested,trace_excluded=trace_skip,rank_tests=rank_test))
    assert len(trials)==28
    return dict(no_half_rank=allint,order_10=trials)
if __name__=='__main__':
    d=calc()
    if argv[1:]==['--emit']:print(json.dumps(d,separators=(',',':')))
    else:
        assert json.loads(json.dumps(d))==json.loads((Path(__file__).parent.parent/'certificates/rank.json').read_text())
        print('28 order-10 base shapes; all half-projection cases fail rank.')
