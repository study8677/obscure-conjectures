from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from marked import evaluate
import json,re,sys
base=Path(__file__).resolve().parents[1]/'certificates'
closed=[];keep=[]
for line in (base/'rank-one-input.txt').read_text().splitlines():
    assert line.startswith('survivor 312 ') and line.endswith(': retain')
    n,d,h,a,b,c,u,v,w,H=map(int,re.findall(r'\d+',line))
    row=(n,d,h,(a,b,c),(u,v,w),H)
    if c-h==2 and H>36:
        st=StringIO()
        with redirect_stdout(st):ok=evaluate(row)
        if ok:closed.append({'row':row,'log':st.getvalue()});continue
    keep.append(row)
assert len(closed)==8 and len(keep)==7
assert [f'312-{d}-{h}-a{a}' for _,d,h,(a,b,c),_,_ in keep]==(base.parent/'scripts/keys.txt').read_text().splitlines()
out={'marked_exclusions':closed,'gram_inputs':keep}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert json.loads(json.dumps(out))==json.loads((base/'screen.json').read_text())
