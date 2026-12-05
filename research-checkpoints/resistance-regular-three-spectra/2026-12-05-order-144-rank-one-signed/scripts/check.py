"""Check exact projector arithmetic and integer bounds in PROOF.md."""
from fractions import Fraction as F
import json
n,lo,hi,j,a,b=144,55,58,6,48,60
H=(j+19*a+123*b-n*lo)//(hi-lo)
assert j+19*a+123*b == (n-H)*lo+H*hi and H==126
J=F(a*b,n)
k=(j-a)*(j-b)
diag=[v*v+v-(a+b)*v+a*b-J for v in (lo,hi)]
assert diag==[0,18] and diag[1]*H==k
xscale=F(b-j,H)
delta=2-4*xscale
norm=2-F(b,n)-xscale
allowed={x:[s for s in (-1,0,1) if (s-2*xscale*x)**2<=delta*norm] for x in (-1,1)}
assert allowed=={-1:[-1],1:[1]} and H>2*hi
z=hi-j
assert H%2==0 and 0<=z<H//2-1
lb=2*z-(H//2-2)
cn=J+diag[1]
assert lb>cn
print(json.dumps({
    'counts':[n-H,H], 'projector_diagonal':list(map(str,diag)),
    'allowed_differences':allowed, 'projection_bound':str(delta*norm),
    'opposite_edge_incidence': [H,2*hi],
    'same_sign_nonedge_common_neighbors': [lb,str(cn)]
},sort_keys=True,indent=2))
