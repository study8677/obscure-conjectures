from collections import Counter
import itertools
import sys,json
import verify_extra as v
read=open(sys.argv[2]).read()
_,P=v.read_input(read)
r=P.r
seq=list(map(int,read.split()))[1:]; g=[seq[4*i:4*i+4] for i in range(4)]
D=v.det(g)
Q=[[(-1)**(i+j)*v.det([[g[u][w] for w in range(4) if w!=i] for u in range(4) if u!=j]) for j in range(4)] for i in range(4)]
raw=[tuple(3*x+2 for x in z) for z in P.z]
vec=[tuple(v.dot(row,x) for row in Q) for x in raw]
V=[tuple(v.dot(row,x)%D for row in Q) for x in raw]
uniq=sorted(set(V));ri=[V.index(x) for x in uniq]
N=[sum(1<<j for j,x in enumerate(ri) if j!=i and v.dot(uniq[i],raw[x])%D==0) for i in range(len(uniq))]
def ix(m):
 while m:
  l=m&-m;m-=l;yield l.bit_length()-1
def enum(chosen,p,x):
 if not (p|x):
  yield chosen;return
 u=max(ix(p|x),key=lambda t:(p&N[t]).bit_count())
 for j in list(ix(p&~N[u])):
  h=1<<j;yield from enum(chosen|h,p&N[j],x&N[j]);p&=~h;x|=h
cl=[tuple(i for i,x in enumerate(V) if mask>>uniq.index(x)&1) for mask in enum(0,(1<<len(uniq))-1,0)]

assert len(cl)==2 and all(len(c)==142 for c in cl)
pi=(1,0,3,2)
assert all(g[pi[i]][pi[j]]==g[i][j] for i in range(4) for j in range(4))
lookup={(P.degs[i], P.z[i]):i for i in range(len(P.A))}
assert len(lookup)==len(P.A)
def swap(i):
    return lookup[(P.degs[i],tuple(P.z[i][j] for j in pi))]
assert {swap(i) for i in cl[0]}==set(cl[1])
assert {swap(i) for i in P.B}==set(P.B)
print("Lattice covers:",len(cl),"sizes",*(len(c) for c in cl),"swapped by the marked Gram symmetry")
def wd(i,j,e):
 p=v.exact(v.dot(vec[i],raw[j]),D)
 return v.exact(p+13,3)+(P.degs[i]+P.degs[j]-68)*e
def fx(C):
 modes={(i,j):P.mode[i][j] for i in C for j in C}
 out=[]
 from functools import lru_cache
 @lru_cache(maxsize=None)
 def ip(U,x):return v.dot(P.z[x],U)
 def step(i,j,e):
    w=wd(i,j,e); di,dj=P.degs[i],P.degs[j]
    targi=[(di-6)*x-P.mark_shift-e*y for x,y in zip(P.z[i],P.z[j])]
    targj=[(dj-6)*x-P.mark_shift-e*y for x,y in zip(P.z[j],P.z[i])]
    u=[x for x in C if modes[i,x]&2 and modes[j,x]&1]
    z=[x for x in C if modes[j,x]&2 and modes[i,x]&1]
    c=[x for x in C if modes[j,x]&2 and modes[i,x]&2]
    A=di-e-w; B=dj-e-w
    if (not u and A) or (not z and B) or (not c and w):return False
    dirs=[tuple(int(k==l) for k in range(r)) for l in range(r)]
    dirs.extend((vec[i],vec[j],tuple(x-y for x,y in zip(vec[i],vec[j])),tuple(x+y for x,y in zip(vec[i],vec[j]))))
    for U in dirs:
     def bd(S):
      if not S:return 0,0
      a=[ip(U,x) for x in S]
      return min(a),max(a)
     a,b=bd(u);x,y=bd(z);s,t=bd(c)
     I=v.dot(targi,U);J=v.dot(targj,U)
     lo=max(s*w,I-A*b,J-B*y);hi=min(t*w,I-A*a,J-B*x)
     if lo>hi:return False
    return True
 count=0
 while True:
  small=0
  for i,j in itertools.combinations_with_replacement(C,2):
   old=modes[i,j];new=old
   for e in [0,1]:
    if old&(1<<e) and not step(i,j,e):new&=~(1<<e)
   if old!=new:
    modes[i,j]=modes[j,i]=new
    small+=1;out.append((i,j,old,new))
  count+=small
  print('round',small,flush=True)
  if not small:break
 print('removed',count,'none',sum(old and not new for i,j,old,new in out),flush=True)
 return modes

C0=cl[0]
M=fx(C0)
P.mode={i:{j:M[i,j] for j in C0} for i in C0}
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def system(C):
 n=len(C); A=[]; b=[]
 def link(terms,L,U):
  r=[0]*(2*n)
  for j,x in terms:r[j]+=x
  if U is not None:A.append(r); b.append(U)
  if L is not None:A.append([-x for x in r]);b.append(-L)
 upper=[P.caps[t] for t in C]+[1]*n
 for j,U in enumerate(upper):link([(j,1)],None,U)
 for j,B in enumerate(P.b):link([(i,P.A[t][j]) for i,t in enumerate(C)],B,B)
 for i,t in enumerate(C):
  pre=int(t in P.B)
  if pre:link([(i+n,1)],1,1)
  cap=P.caps[t]+pre
  link([(i,1),(i+n,-cap)],None,-pre)
  link([(i,1),(i+n,-1)],-pre,None)
  forces=[(j,int(r in P.B)) for j,r in enumerate(C) if P.mode[t][r]==2]
  link([(j,1) for j,s in forces]+[(i+n,261)],None,261+P.degs[t]+int(P.mode[t][t]==2)-sum(s for j,s in forces))
  compatibles=[(j,int(r in P.B)) for j,r in enumerate(C) if P.mode[t][r]&2]
  link([(j,1) for j,s in compatibles]+[(i+n,-(P.degs[t]+int(bool(P.mode[t][t]&2))))],-sum(s for j,s in compatibles),None)
 return A,b,upper
def maximal():
    N={i:{j for j in C0 if j!=i and P.mode[i][j]} for i in C0}
    def visit(chosen,poss,excluded):
        if not poss and not excluded:
            yield tuple(sorted(chosen));return
        u=max(poss|excluded,key=lambda j:(len(poss&N[j]),-j))
        for j in sorted(poss-N[u]):
            yield from visit(chosen|{j},poss&N[j],excluded&N[j])
            poss.remove(j);excluded.add(j)
    B=set(P.B)
    return set(visit(B,set.intersection(*(N[i] for i in B)),set()))
def check(C,nodes):
    A,b,upper=system(C); n=len(upper); seen=set()
    def go(j,A,b):
        assert type(j) is int and 0<=j<len(nodes) and j not in seen
        seen.add(j)
        tag,*args=nodes[j]
        if tag=='f':
            y,=args
            assert len(y)==len(b) and all(type(z) is int and z>=0 for z in y)
            assert all(dot(y,c)>=0 for c in zip(*A)) and dot(y,b)<0
        else:
            assert tag=='b'
            i,q,lo,hi=args
            assert type(i) is int and 0<=i<n and type(q) is int and 0<=q<upper[i]
            e=[int(k==i) for k in range(n)]
            go(lo,A+[e],b+[q]);go(hi,A+[[-x for x in e]],b+[-q-1])
    go(0,A,b)
    assert seen==set(range(len(nodes)))
left=maximal()
assert len(left)==13
total=0
for line in open(sys.argv[3]):
    C,nodes=json.loads(line)
    C=tuple(C); assert C in left
    left.remove(C); check(C,nodes);total+=len(nodes)
assert not left
print('All 13 maximal compatible type supports excluded by exact branch certificate:',total,'nodes.')
