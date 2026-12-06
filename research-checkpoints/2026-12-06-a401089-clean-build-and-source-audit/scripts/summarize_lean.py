"""Normalize the verified module counts, omitting paths and raw logs."""
from pathlib import Path
import json,re,sys
a,b=map(lambda s:Path(s).read_text(),sys.argv[1:])
def read(p,t):
    x=re.findall(p,t,re.M)
    d={k:int(v) for k,v in x}
    assert len(x)==len(d)==65
    return d
a0=read(r'^OWNED (\w+) (\d+)$',a)
b0=read(r'^SOURCE_COUNT (\w+) (\d+)$',b)
assert set(a0)==set(b0)
print(json.dumps({"compiled":a0,"source":b0},sort_keys=True,indent=2))
