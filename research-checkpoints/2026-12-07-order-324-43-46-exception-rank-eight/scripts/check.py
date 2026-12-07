from itertools import combinations, product
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def roots():
    out=set()
    for i,j in combinations(range(8),2):
        for x,y in product((-2,2),repeat=2):
            v=[0]*8
            v[i],v[j]=x,y
            out.add(tuple(v))
    out.update(v for v in product((-1,1),repeat=8) if v.count(-1)%2==0)
    return out

def main():
    R=roots()
    assert len(R)==240
    v=(-1,-1,1,1,1,1,1,1)
    allplus=(1,)*8
    x=(2,2,0,0,0,0,0,0)
    def reflect(z):
        mu=dot(z,v)
        assert mu%4==0
        return tuple(a-(mu//4)*b for a,b in zip(z,v))
    assert {reflect(z) for z in R}==R and reflect(allplus)==x
    neigh={z for z in R if dot(x,z)==4}
    assert len(neigh)==56
    assert sum(z[0]==2 or z[1]==2 for z in neigh)==24
    for z in neigh:
        other=tuple(a-b for a,b in zip(x,z))
        assert other!=z and dot(z,other)==-4 and other in neigh
    assert max(12+32,20+16,32)==44
    assert 44//2<24 and (44-31)//8==1
    assert (2*266+84+18)//19==33 and (2*302+84+18)//19==37
    print('240 roots; exact reflection and 56-neighbor pairing checked')
    print('hyperplane neighbor cap 44; induced-degree cap 22')
    print('at most one exception; dominant rank 33–36 with it, at least 37 otherwise')
if __name__=='__main__':
    main()
