from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
import re
from cut import evaluate
seen=Counter();closed=Counter()
for row in open('certificates/input.txt',encoding='utf-8'):
    if not re.fullmatch(r'survivor (297|300) .* integer .* : retain\n',row):
        continue
    n,d,h,a,b,c,r,s,t,H=map(int,re.findall(r'\d+',row))
    if c!=h+2 or H<=36:
        continue
    seen[n]+=1
    buf=StringIO()
    with redirect_stdout(buf):
        good=evaluate((n,d,h,(a,b,c),(r,s,t),H))
    if good:
        print(buf.getvalue(),end='')
        closed[n]+=1
assert dict(seen)=={297:7,300:45}
assert dict(closed)=={297:6,300:29}
print('Excluded:',sorted(closed.items()))
