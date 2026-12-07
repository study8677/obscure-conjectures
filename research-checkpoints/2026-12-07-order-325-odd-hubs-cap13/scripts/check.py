from math import comb
def W(n,t):
    if not n:
        assert not t
        return 0
    q,r=divmod(t,n)
    return (n-r)*comb(q,2)+r*comb(q+1,2)
for H,K,B,expect in [(33,14,678,321),(37,18,902,456)]:
    N=H-14
    top=0
    for d in range(14*(H-22)//13+1):
      s=N-d
      for u in range(d+1):
       for e in range(comb(d,2)+1):
        if (14*d+u)**2>240*(3*d+2*e):continue
        for x in range(d*s+1):
         if W(d,2*e)+W(s,x)+u*(d-1)<=(K-13)*comb(d,2)+3*e:
          top=max(top,91+2*s+13*d+u+e+x+comb(s,2))
    assert top==expect and top<(B+14)//2
    print(f"{H=} triangle_cap={top} required={(B+14)//2}")
