from math import isqrt
rows=[(324,23,25,4,18,27),(324,31,34,3,27,36),(324,41,43,4,36,45),
      (325,32,33,5,26,35),(325,36,37,5,30,39)]
out=[]
for N,l,H,x,y,M in rows:
    d=M-l
    K=d*d+l-9*d
    U=isqrt((H-14)*K)+7-d
    p=x*y*M
    assert p%N==0
    C=H**3+2*H*H+l*H-(x+y+M)*(H*H+H)+(x*y+x*M+y*M)*H-p+p//N
    z=min(h for h in range(H+1) if (C+(H-l)*h)%2==0 and C+(H-l)*h<=h*(H-9)+(H-h)*U)
    out.append((C,U,z))
assert out==[(312,8,19),(697,16,27),(1280,27,24),(678,20,6),(902,24,6)]
print(out)
