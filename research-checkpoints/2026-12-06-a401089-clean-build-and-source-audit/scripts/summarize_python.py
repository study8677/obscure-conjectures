"""Extract independent finite coverage and exact counts, not raw logs."""
from pathlib import Path
import json,re,sys
s='\n'.join(Path(x).read_text() for x in sys.argv[1:])
def one(p):
    m=re.findall(p,s,re.M);assert len(m)==1,(p,m)
    return list(map(int,m[0])) if isinstance(m[0],tuple) else int(m[0])
exact=[list(map(int,r)) for r in re.findall(r'^full exact (\d+) (\d+)$',s,re.M)]
corn=[list(map(int,r)) for r in re.findall(r'^n=(\d+): (\d+) pentagons, (\d+) chord triples, (\d+) positive support matches$',s,re.M)]
assert [n for n,c in exact]==list(range(1,32))+[35,42,43,49,60,70,84,105]
assert [n for n,c,t,p in corn]==list(range(1,13))
d={'exact_counts':exact,'direct_corner_counts':corn}
d['odd_codes_and_counts']=one(r'^(\d+) bijective integer codes; (\d+) independent whole counts; last \(\d+, \d+\)$')
d['even_exponents_and_counts']=one(r'^(\d+) independent four-exponent tests; (\d+) independent full even counts; last \(\d+, \d+\)$')
d['even_orbit_codes_and_parameters']=one(r'^(\d+) distinct tuple codes checked for (\d+) even-size parameters$')
d['direct_corner_triples']=sum(t for n,c,t,p in corn)
print(json.dumps(d,sort_keys=True,indent=2))
