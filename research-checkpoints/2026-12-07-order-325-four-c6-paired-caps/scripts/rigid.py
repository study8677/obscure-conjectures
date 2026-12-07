from fractions import Fraction as F
from itertools import product

keys=('1,17,20,23,23,23,23','1,18,19,23,23,23,23')
E=F(29,35)
def vals(k,D):
    listed={0:8} if k==0 else ({F(k,10):8}if k>0 else {F(k,10):8+k,F(1)+F(k,10):-k})
    count={}
    for z,m in listed.items():
        for b in (0,1):
            q=b-z
            if q*q<=F(7,20)*D:
                count[q]=count.get(q,0)+m
    return [x for x,m in count.items()if m>=5]
def check(R,k,D,c):
    V=vals(k,D);q=F(3,10)
    ans=[]
    for diff in (-1,0,1):
        means=(F(1,2),)if diff else(0,1)
        for y in product(V,repeat=4):
            Y=sum(y)
            t=sum(v*v for v in y)*4-F(8,13)*Y*Y
            for a in {u-z for u,z in product(means,V)}:
                if not all(a+z in means for z in y):continue
                z=a+F(2,13)*Y
                d0=D-t-z*z/F(7,13)-F(diff*diff,2)
                c0=c-F(6,13)*Y-F(5,7)*z
                if d0>=0 and c0*c0<=(R-E)*d0:
                    ans.append((a,diff,y,d0,c0))
    return ans
