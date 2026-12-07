from itertools import combinations,permutations,combinations_with_replacement
from math import comb
from fractions import Fraction

def edge(x,y): return (min(x,y),max(x,y))
def cyc(W):return frozenset(edge(W[i-1],W[i])for i in range(len(W)))
def degrees(E,n):return tuple(sum(i in x for x in E) for i in range(n))

def iso(A,B,n):  # exact backtracking with degree and earlier adjacency checks
    d,e=degrees(A,n),degrees(B,n)
    if sorted(d)!=sorted(e):return False
    a,b=([set()for _ in range(n)] for _ in range(2))
    for E,Z in [(A,a),(B,b)]:
      for x,y in E:Z[x].add(y);Z[y].add(x)
    cs=tuple(sorted((i for i in range(n)),key=lambda i:(-d[i],sorted(d[j]for j in a[i]))))
    lookup=[tuple(j for j in range(n) if d[i]==e[j] and sorted(d[k]for k in a[i])==sorted(e[k]for k in b[j])) for i in cs]
    def rec(P,used):
        if len(P)==n:return True
        k=len(P);u=cs[k]
        return any(not (used>>v)&1 and all((cs[i]in a[u])==(P[i]in b[v])for i in range(k)) and rec(P+[v],used|1<<v) for v in lookup[k])
    return rec([],0)

def add_cycles(E,n,length):
    for use in range(1,min(n,length)+1):
      if n+length-use>11:continue
      for old in combinations(range(n),use):
        # Fix the smallest old site first; new labels are in encounter order.
        for slots in combinations(range(1,length),use-1):
          for order in permutations(old[1:]):
            it=iter(order); fresh=iter(range(n,n+length-use))
            U=(old[0],)+tuple(next(it) if i in slots else next(fresh) for i in range(1,length))
            F=cyc(U)
            if not E&F:yield E|F,n+length-use

def catalog():
    cache={}
    def admit(E,n):
      k=len(E),n,tuple(sorted(degrees(E,n)))
      bucket=cache.setdefault(k,[])
      if not any(iso(E,F,n) for F in bucket):
        bucket.append(E);return True
      return False
    for length in range(3,10):
      admit(cyc(tuple(range(length))),length)
    for m in range(3,7):
      for (_,n,_),group in [(k,v)for k,v in cache.items() if k[0]==m]:
       for E in group:
        for length in range(3,10-m):
         for F,t in add_cycles(E,n,length):admit(F,t)
    return [(len(E),n,E) for (_,n,_),group in sorted(cache.items())for E in group]

def pack(comps,i=0,edges=0,n=0,cur=frozenset()):
    yield edges,cur
    for j in range(i,len(comps)):
      d,k,E=comps[j]
      if edges+d<=9 and n+k<=11:
        yield from pack(comps,j,edges+d,n+k,cur|frozenset((n+x,n+y) for x,y in E))

def facts(E,L,M,B,K):
    N=11
    V=(1<<N)-1
    Bm=[0]*N
    for i,j in combinations(range(N),2):
      if (i,j)not in E:Bm[i]|=1<<j; Bm[j]|=1<<i
    m=55-len(E)
    independent=[]
    for j in range(5):
      for J in combinations(range(N),j):
        z=sum(1<<i for i in J)
        if all(not Bm[i]&z for i in J):
          inside=V^z
          e=sum((Bm[i]&inside).bit_count() for i in range(N) if inside>>i&1)//2
          independent.append((z,inside,e,J))
    half=[(z,P,e,J) for z,P,e,J in independent if e<=L and e%2==0 and Fraction((2*len(J)-7)**2,16)<= (Fraction(325,M)-Fraction(11,4))/4]
    for z,P,e,J in half:
      W=sum(comb((Bm[i]&P).bit_count(),2)for i in range(N) if P>>i&1)
      l=L-e
      def I(z):return sum((Bm[i]&z).bit_count() for i in range(N) if z>>i&1)//2
      integral=max((sum((Bm[i]&P).bit_count() for i in H if P>>i&1)for _,_,_,H in independent if len(H)<=2))
      vals=[I(P&P1) for z1,P1,e1,_ in half if (z^z1).bit_count() in (3,4) and I(P&P1)<=K]
      upper=W+sum(sorted(vals+[integral]*l,reverse=True)[:l])+comb(l,2)
      if 2*upper>=B+e:
        yield m,J,e,W,integral,vals,upper
if __name__=='__main__':
    C=catalog()
    from collections import Counter
    print("connected complement types by edge count",sorted(Counter(m for m,n,E in C).items()))
    C2=list(pack(C))
    print("all complement types by edge count",sorted(Counter(m for m,E in C2).items()))
    assert Counter(m for m,E in C2)=={0:1,3:1,4:1,5:1,6:3,7:4,8:7,9:13}
    for L,M,B,K in [(32,35,488,17),(36,39,684,21)]:
      tested=0
      for missing,E in C2:
        if missing%2==0:continue
        tested+=1
        assert not list(facts(E,L,M,B,K)),(L,missing,E)
      assert tested==19
      print(L,tested,"eligible complement types, zero retained")
    assert 2*3-4==2
    assert 6*5*4//2+2*7*6//2==102
    assert 2*(102+10*10+45)<488+22
    assert 2*(102+14*10+91)<684+22
    print("order-12 extremal profile fails both triangle bounds")
