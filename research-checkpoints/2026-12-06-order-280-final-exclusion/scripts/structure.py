import sys
ok=[]
for r in open(sys.argv[1]):
    k,A,B,p,q,c,x=map(int,r.split())
    assert (p,q)==(0,0)
    if x:ok.append((k,A,B,c))
assert set(ok)=={(8,1,11,0),(8,5,7,2),(8,5,7,3),(8,5,7,4),(8,6,6,3),(8,6,6,4)}
pairs={(A,B) for k,A,B,c in ok}
def N(a):
    return {i if a==j else j for i,j in pairs if a in (i,j)}
assert [(A,B,c) for k,A,B,c in ok if c and not (N(A)&N(B))]==[(5,7,2),(5,7,3),(5,7,4)]
for p in range(1,6):
    s=12-2*p
    for t in range(2,13):
        for l in range(s,13):
            if p+t+l<=12:
                assert l+2*(12-p-t-l)<12-t
print('only K11 and line graphs of 6-regular bases remain as ordinary types; attached components have size 12')
