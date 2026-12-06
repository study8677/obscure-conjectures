from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from contextlib import redirect_stdout
from io import StringIO
from marked import evaluate
import json,re,sys
base=Path(__file__).resolve().parents[1]/'certificates'
marked=[];direct=[];gram=[];other=[]
for line in (base/'rank-one-input.txt').read_text().splitlines():
    assert line.startswith('survivor 315 ') and line.endswith(': retain')
    n,d,h,a,b,c,u,v,w,H=map(int,re.findall(r'\d+',line))
    row=(n,d,h,(a,b,c),(u,v,w),H)
    if c-h==2 and H>36:
        st=StringIO()
        with redirect_stdout(st):ok=evaluate(row)
        if ok:marked.append({'row':row,'log':st.getvalue()});continue
    z=F(b*c,n);s=z.denominator;o=z.numerator
    P=lambda x:s*(x*x+x-(b+c)*x+b*c)-o
    q=isqrt(P(d)*P(h))
    W=max((s*(j+b+c-d-h)-o for j in range(d) if -q<=s*(j+b+c-d-h)-o<=q),default=-10**8)
    kh=a*P(h)//(P(h)-W) if P(h)>W else n+1
    kl=a*P(d)//(P(d)-W) if P(d)>W else n+1
    if kh<h-(H-1) or kl<d-(n-H-1):
        direct.append({'row':row,'high_upper_lower':[kh,h-(H-1)],'low_upper_lower':[kl,d-(n-H-1)]});continue
    if u<=3:gram.append(row)
    else:other.append(row)
assert (len(marked),len(direct),len(gram),len(other))==(11,1,14,4)
assert [f'315-{d}-{h}-a{a}' for _,d,h,(a,b,c),_,_ in gram]==(base.parent/'scripts/keys.txt').read_text().splitlines()
out={'marked':marked,'direct':direct,'gram_input':gram,'remaining':other}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert json.loads(json.dumps(out))==json.loads((base/'screen.json').read_text())
