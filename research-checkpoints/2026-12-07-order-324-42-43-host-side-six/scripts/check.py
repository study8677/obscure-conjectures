from fractions import Fraction as F
def main():
    t=7
    triples=[]
    for s in range(20,44):
        v=s+t
        for p in (0,1):
            cap_small=s-(s-p)%2
            cap_large=t-(t-p)%2
            caps=[k*cap_small+(t-k)*(12+(p if k<6 else -p)) for k in range(7)]
            for N in range(v-1,min(188,s*t,s*cap_large,max(caps))+1):
                if N%2!=s*p%2 or N%2!=t*p%2:continue
                outside=188-N
                dmax=min(42,2*((outside-1)//2)) if outside else 0
                low_cost=max(F(outside,24),F(outside,2+dmax))
                if F(s*t,v)+low_cost<=F(36,5):
                    triples.append((s,p,N,(272+2*N-45*t)//(s-t)))
    assert min(s for s,p,N,k in triples)==23
    assert max(k for s,p,N,k in triples)==15
    assert all(2*s+17*t>147 for s,p,N,k in triples)
    assert F(36,5)-7==F(1,5) and max(F(2,5),F(3,5))<1
    assert all(F(2*(s+t),s+t-4)<3 for s,p,N,k in triples)
    assert 30-2*(7-1)==18>13 and 7-1+1>6
    print(len(triples),'coarse triples; s >=23 and adjusted degree k <=15')
    print('residual norm branch 1/5; six side modes plus top mode')
if __name__=='__main__':
    main()
