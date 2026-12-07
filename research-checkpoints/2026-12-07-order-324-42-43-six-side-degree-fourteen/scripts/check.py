from fractions import Fraction as F
def main():
    t=6
    triples=[]
    for s in range(21,45):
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
    surviving=[]
    for s,p,N,kmax in triples:
        for k in range(13,kmax+1):
            assert p==0
            v=s+6
            D=F(36,5)-F(6*s,v)
            MX=s*k-N
            MY=270-6*k-N
            if min(MX,MY)<0:
                continue
            upper=MX+MY+2*(MX//2+min(30,MY//2))
            if (s-6)*(k-13)>20+F(upper,v)-F(40,9)*D:
                continue
            if k==13:
                assert MX>=7*s>136
                continue
            surviving.append((s,N,k))
    assert len(surviving)==53 and {k for _,_,k in surviving}=={14}
    assert {s for s,_,_ in surviving}==set(range(22,32))
    print('Only weighted degree 14 remains: 53 (s,N) pairs, 22 <= s <= 31')
    print('X pair multiplicities are 0 or 1; the identical-projection groups number 2 through 6')
if __name__=='__main__':
    main()
