"""Exact arithmetic used in the order-204 rank-five obstruction."""
import json
from math import isqrt
n,d,e=204,21,22
x,y,z=3,17,24
m,a,b=5,67,131
h=x*m+y*a+z*b-d*n
l=n-h
off=y*z//n
assert y*z==n*off
q=[j*j+j-(y+z)*j+y*z-off for j in (d,e)]
s=x+y+z;t=x*y+x*z+y*z
assert (s%2,t%2,(x*y*z//n)%2)==(0,1,0)
cubic=s*(e*e+e)-t*e+x*y*z-x*y*z//n
walk=e**3+3*e**2
const=walk-cubic
assert (h,l,q,const)==(14,190,[7,10],300)
hh=q[1]+off+2*e-(y+z)
mixed=isqrt(q[0]*q[1])+off+d+e-(y+z)
k=[v for v in range(e-h+1,e+1) if v%2==0 and const-v<=(e-v)*hh+v*mixed]
assert k==[10,12,14]
cap=h*max(k);badlow=(cap-l)//2
slack=(e-max(k))*hh+max(k)*mixed-(const-max(k))
same_high=e-max(k)-slack+1
best_mixed=max(k)-slack
per_class=isqrt(q[0]*q[1])+off-1-badlow
assert (cap,badlow,slack,same_high,best_mixed,per_class)==(196,3,2,7,12,6)
assert cap-l<2*h and best_mixed>badlow and same_high*per_class>d-1
print(json.dumps(dict(high=h,low=l,norms=q,cubic_diagonal=cubic,
 allowed_high_cross=k,max_cross_edges=cap,max_multi_high_low=badlow,
 slack=slack,min_high_profile=same_high,best_mixed_edges=best_mixed,
 disjoint_neighbors_per_high=per_class,required_low_neighbors=same_high*per_class,
 available_low_neighbors=d-1),sort_keys=True,indent=2))
