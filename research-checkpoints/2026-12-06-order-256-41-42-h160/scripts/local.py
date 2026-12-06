import sys,json
import verify_extra as v
_,P=v.read_input(open(sys.argv[2]).read())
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
  link([(j,1) for j,s in forces]+[(i+n,256)],None,256+P.degs[t]+int(P.mode[t][t]==2)-sum(s for j,s in forces))
  compatibles=[(j,int(r in P.B)) for j,r in enumerate(C) if P.mode[t][r]&2]
  link([(j,1) for j,s in compatibles]+[(i+n,-(P.degs[t]+int(bool(P.mode[t][t]&2))))],-sum(s for j,s in compatibles),None)
 return A,b,upper
def maximal():
    N=[{j for j in range(len(P.A)) if j!=i and P.mode[i][j]} for i in range(len(P.A))]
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
assert len(left)==492
total=0
for line in open(sys.argv[3]):
    C,nodes=json.loads(line)
    C=tuple(C); assert C in left
    left.remove(C); check(C,nodes);total+=len(nodes)
assert not left
print('All 492 maximal compatible type supports excluded by exact branch certificate:',total,'nodes.')
