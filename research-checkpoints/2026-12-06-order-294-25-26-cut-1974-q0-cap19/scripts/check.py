from fractions import Fraction
from pathlib import Path
import ast,json,sys
from small import system,shapes

def scope(H,L):
    a,b=dict(H),dict(L)
    return (not a.get(20,0) and a.get(14,0)<=35 and max(b)<=19
            and b.get(15,0)<=12 and b.get(17,0)<=3 and b.get(19,0)<=1)
table=[ast.literal_eval(l) for l in Path(sys.argv[1]).read_text().splitlines() if l.startswith('(')]
result=[(i,h,l) for i,h,l in table if scope(h,l)]
assert len({i for i,*_ in result})==len(result)
key,y=json.loads(Path(sys.argv[2]).read_text())
_,R,p=next(s for s in shapes() if s[0]==key)
A,b,e,m,_=system(R,p,19,16);Y=dict(y)
assert len(Y)==len(y)
assert all(type(i) is int and type(x) is int and 0<=i<len(b) and (i<e or x>=0) for i,x in Y.items())
assert sum(b[i]*x for i,x in Y.items())<0
assert all(sum(A[i][j]*x for i,x in Y.items())>=0 for j in range(m))
assert 89+Fraction(5,2)*4+5*4<122 and 85+Fraction(7,2)*4<122
assert 112+16<132 and 79+6*4<108 and 99+6<108 and 63+8*4<104
assert all((111-2*g)%11 for g in (0,13,24,26))
ones=[(i,dict(h),dict(l)) for i,h,l in table if dict(h).get(20)==1]
assert len(result)==165 and len(ones)==3
assert all(h.get(14,0)<=1 and h.get(18,0)<=10 and max(l)==19
           and l[19]==1 and not l.get(17,0) and l.get(15,0)<=3 for _,h,l in ones)
print(f'{len(result)} zero-q and {len(ones)} one-q residual tables; {m} exact columns replayed')
