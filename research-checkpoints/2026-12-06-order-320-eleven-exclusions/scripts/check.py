from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import json,sys
from local_moments import parse,tests
from marked import evaluate
base=Path(__file__).resolve().parents[1]/'certificates'
R=[parse(row) for row in (base/'rank-one-input.txt').read_text().splitlines()]
assert len(R)==41 and all(r and r[0]==320 for r in R)
M=[];T=[];left=[]
for row in R:
 n,d,h,(a,b,c),m,H=row
 mark=False
 if c-h==2 and H>36:
    st=StringIO()
    with redirect_stdout(st):mark=evaluate(row)
    if mark:M.append([row,st.getvalue()])
 U,V,lb,ub,A=tests(row)
 if not A:T.append([row,U,V,lb,ub])
 if not(mark or not A):left.append(row)
assert len(M)==9 and len(T)==4 and len(left)==30
out={'marked_exclusions':M,'cut_moment_exclusions':T,'remaining':left}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert json.loads(json.dumps(out))==json.loads((base/'certificate.json').read_text())
