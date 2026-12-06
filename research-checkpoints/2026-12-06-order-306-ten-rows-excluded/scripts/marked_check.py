from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from marked import evaluate
import json,re,sys
base=Path(__file__).resolve().parents[1]/'certificates'
out=[];todo=[]
for line in (base/'rank-one-input.txt').read_text().splitlines():
    assert line.startswith('survivor 306 ') and line.endswith(': retain')
    n,d,h,a,b,c,u,v,w,H=map(int,re.findall(r'\d+',line))
    row=(n,d,h,(a,b,c),(u,v,w),H)
    if c-h==2 and H>36:
        log=StringIO()
        with redirect_stdout(log):result=evaluate(row)
        if result:out.append({'row':row,'log':log.getvalue()});continue
    todo.append(row)
assert len(out)==len(todo)==6
removed={(47,49,6),(56,57,3),(62,63,9),(73,75,3)}
R=[r for r in todo if (r[1],r[2],r[3][0]) not in removed]
assert len(R)==2
D={'marked_exclusions':out,'before_frame_checks':todo,'remaining':R}
print(json.dumps(D,sort_keys=True,indent=2))
if len(sys.argv)>1:assert json.loads(json.dumps(D))==json.loads((base/'marked.json').read_text())
