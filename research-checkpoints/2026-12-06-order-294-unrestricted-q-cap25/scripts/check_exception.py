from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter,defaultdict
import json,sys
from pathlib import Path

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def graph(R):return [[int(dot(a,b)==4)for b in R]for a in R]
def colors(A):
    c=[sum(r)for r in A]
    while True:
        z=[(c[i],tuple(sorted(c[j]for j,v in enumerate(A[i])if v)))for i in range(len(A))]
        Mp={v:i for i,v in enumerate(sorted(set(z)))}
        d=[Mp[x]for x in z]
        if len(set(c))==len(Mp):
            return d,tuple(sorted(z))
        c=d
def iso(A,B,c,d):
    n=len(A);M={};U=set(range(n))
    V=[{j for j in range(n)if d[j]==c[i]}for i in range(n)]
    def S(i):
        return [j for j in sorted(V[i]&U)if all(A[i][k]==B[j][l]for k,l in M.items())]
    def go():
        if not U:return [M[i]for i in range(n)]
        i,Q=min(((i,S(i))for i in range(n)if i not in M),key=lambda x:len(x[1]))
        for j in Q:
            M[i]=j;U.remove(j);m=go()
            if m is not None:return m
            U.add(j);del M[i]
    return go()
def rref(G):
    n=len(G[0]);A=[list(map(F,x))for x in G];p=0
    for j in range(n):
        k=next((i for i in range(p,len(A))if A[i][j]),None)
        if k is None:continue
        A[p],A[k]=A[k],A[p];q=A[p][j];A[p]=[x/q for x in A[p]]
        for i in range(len(A)):
            if i==p:continue
            q=A[i][j]
            if q:A[i]=[x-q*y for x,y in zip(A[i],A[p])]
        p+=1
    return p,A
def profiles(Q):
 B=[]
 for j in range(len(Q)):
    if rref([[Q[i][l] for l in B+[j]]for i in B+[j]])[0]>len(B):B.append(j)
 n=len(B);G=[[Q[i][j]for j in B]for i in B]
 k,U=rref([list(r)+[int(i==j)for j in range(n)]for i,r in enumerate(G)])
 J=[r[n:]for r in U]
 for p in product((0,1),repeat=n):
    a=[dot(r,p)for r in J];q=dot(a,p)
    if q>3:continue
    V=[sum(Q[i][j]*u for j,u in zip(B,a))for i in range(len(Q))]
    if any(x not in (0,1)for x in V)or not any(V) or sum(V)>25 or (sum(V)%2==0 and q>F(5,2)):continue
    yield tuple(map(int,V)),q,a
def system(A):
 n=len(A);Q=[[2 if i==j else A[i][j]for j in range(n)]for i in range(n)]
 D=list(sum(r)for r in A);K=[26-d for d in D]
 V=[(m,q,a)for m,q,a in profiles(Q)if all(dot(m,row)<=(16 if m[i]else 14)for i,row in enumerate(A))]
 rows=[[m[i]for m,q,a in V]for i in range(n)]
 b=K[:]
 for i,r in enumerate(A):
    T=sum(r[j]*r[k]*A[j][k]for j,k in combinations(range(n),2))
    rows.append([-m[i]*dot(m,r)for m,q,a in V])
    b.append(-(452-17*K[i]-2*T))
 for i,j in combinations(range(n),2):
    rows.append([m[i]*m[j]for m,q,a in V]);b.append((19 if A[i][j]else 16)-dot(A[i],A[j]))
 for j,(m,q,_)in enumerate(V):
    cap=min(1 if sum(m)>14 else 172,int(F(2)/(q-1))if q>1 else 172)
    if cap<172:
     rows.append([int(i==j)for i in range(len(V))]);b.append(cap)
 # A stronger full-S projected covariance: S<=25I+3ee^T. Directions x_h and x_h±x_l.
 for I in [[(i,1)]for i in range(n)]+[[(i,1),(j,s)]for i,j in combinations(range(n),2)for s in (-1,1)]:
    nn=sum(Q[i][j]*a*c for i,a in I for j,c in I)
    sh=sum(sum(Q[i][j]*x for i,x in I)**2 for j in range(n))
    f=sum(s for i,s in I)
    rows.append([7*(sum(m[i]*x for i,x in I))**2 for m,q,a in V])
    b.append(175*nn+2*f*f-7*sh)
    rows.append([-x for x in rows[-1]])
    b.append(7*sh-49*nn-14*f*f)
 return rows,b,n,len(V),[q for m,q,a in V]
def input():
    M=defaultdict(list);N=0
    for l in open(sys.argv[1]):
      if not l.startswith('['):continue
      m,o,mask,R=json.loads(l)
      A=graph(R);c,k=colors(A)
      for i,B,d in M[k]:
       p=iso(A,B,c,d)
       if p is not None:break
      else:
       i=N;N+=1;p=list(range(len(A)));M[k].append((i,A,c));yield i,A
L=dict(json.loads(l)for l in open(sys.argv[2])if l.startswith('['))
C=Counter();n=0
for i,G in input():
 n+=1
 D=Counter(sum(r)for r in G);profile=(D[10],D[8],D[12],D[6])
 if i not in L:
   assert profile in ((0,10,0,0),(0,0,0,7),(0,0,0,8),(0,3,0,9),(0,0,0,10),(0,0,0,12)),(i,profile)
   rank,_=rref([[2 if j==i else x for j,x in enumerate(row)] for i,row in enumerate(G)])
   minimum={(0,10,0,0):6,(0,0,0,7):7,(0,0,0,8):4,
            (0,3,0,9):6,(0,0,0,10):5,(0,0,0,12):6}
   assert rank>=minimum[profile],(i,profile,rank)
   if profile==(0,0,0,10):
       edges=list(combinations(range(5),2))
       T=[[int(i!=j and bool(set(x).intersection(y))) for j,y in enumerate(edges)]
          for i,x in enumerate(edges)]
       dc,k=colors(G);dt,l=colors(T)
       assert k==l and iso(G,T,dc,dt) is not None
   C[profile]+=1
   continue
 Y=L.pop(i)
 A,b,E,M,_=system(G)
 assert len(dict(Y))==len(Y) and all(type(j)is int and type(v)is int and 0<=j<len(b) and (j<E or v>=0)for j,v in Y)
 assert sum(b[j]*v for j,v in Y)<0
 assert all(sum(A[j][k]*v for j,v in Y)>=0 for k in range(M))
assert not L
print(n,sorted(C.items()))
