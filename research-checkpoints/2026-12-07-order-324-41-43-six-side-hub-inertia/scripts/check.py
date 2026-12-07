from pathlib import Path
from functools import lru_cache
from itertools import combinations_with_replacement
from fractions import Fraction as F
from collections import Counter
import runpy,sys,json
root=Path(__file__).resolve().parents[1]
P=root.parent/'2026-12-07-order-324-41-43-six-side-four-mark-branches'
sys.path.insert(0,str(P/'scripts'))
from math import ceil
@lru_cache(None)
def val(s,N,k,p,g,mode):
    cap=min(s,36,45-k)
    D=range(2-p,cap+1,2)
    remain=0
    total=0;rejected=Counter()
    for seq in combinations_with_replacement(D,6):
        if sum(seq)!=N:continue
        total+=1
        H=[h for h in seq if h>=10]
        h=len(H)
        if h>mode:
            rejected['hubs']+=1;continue
        if h<mode:
            remain+=1;continue
        if 9 in seq:
            rejected['zero']+=1;continue
        d0=h+1+(p-h-1)%2
        missing=h*s-sum(H)
        factor=sum(F(1,v-9)for v in H)
        if any(F(d*d)> (9-d)*((9-d0)*d+2*min(missing,h*d)+d*d*factor) for d in seq if d<=8):
            rejected['one']+=1;continue
        if s==22 and h==4 and seq==(6,6,22,22,22,22):
            q=F(-18,4)-F(80,100)+12-6-F(4,13)*(F(6,2)-F(16,10))**2
            assert q==F(63,650)>0
            rejected['shared']+=1;continue
        remain+=1
    return total,remain,dict(rejected)
if __name__=='__main__':
 Q=runpy.run_path(str(P/'scripts/check.py'))
 target=Q['left']
 R=[];st=Counter()
 for s,mode,N,k,f,g,p,tag in target:
    total,remain,rej=val(s,N,k,p,g,mode)
    if not remain:R.append([[s,mode,N,k,f,g,p],total,rej])
    else:st[k]+=1
 print('fully excluded',len(R),'remaining',st,flush=True)
 print('which kk11',[z for z in R if z[0][3]==11],flush=True)
 assert R==json.loads((root/'certificates/hub_results.json').read_text())
 assert len(R)==75 and st=={10:933}
 print('PASS: no level-eleven profile survives; 933 level-ten profiles remain')
