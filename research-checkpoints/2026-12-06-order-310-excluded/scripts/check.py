from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from marked import evaluate
from math import isqrt
import json,re,sys
base=Path(__file__).resolve().parents[1]/'certificates'
out=[];todo=[]
for line in (base/'rank-one-input.txt').read_text().splitlines():
    assert line.startswith('survivor 310 ') and line.endswith(': retain')
    n,d,h,a,b,c,u,v,w,H=map(int,re.findall(r'\d+',line))
    row=(n,d,h,(a,b,c),(u,v,w),H)
    if c-h==2 and H>36:
        log=StringIO()
        with redirect_stdout(log):result=evaluate(row)
        if result:out.append({'row':row,'log':log.getvalue()});continue
    todo.append(row)
assert len(out)==3 and {(r[1],r[2])for r in todo}=={(33,38),(57,59),(65,68),(69,72)}
n,d,h,(a,b,c),_,H=next(r for r in todo if r[1]==33)
assert b*c%n==0
z=b*c//n
P=lambda x:x*x+x-(b+c)*x+b*c-z
assert (P(d),P(h))==(15,20)
mx=isqrt(P(d)*P(h))
kmax=a*P(h)//(P(h)-mx)
assert (mx,kmax,h-(H-1))==(17,6,33)
assert kmax<h-(H-1)
D={'marked_exclusions':out,'projector_mixed_lower_upper':[33,6],'frame_rows':[r for r in todo if r[1]!=33]}
print(json.dumps(D,sort_keys=True,indent=2))
if len(sys.argv)>1:assert json.loads(json.dumps(D))==json.loads((base/'screen.json').read_text())
