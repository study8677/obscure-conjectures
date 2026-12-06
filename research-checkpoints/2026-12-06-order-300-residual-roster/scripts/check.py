import ast,gzip,re,sys
from pathlib import Path
p=Path(sys.argv[1])
def source(name):
    return gzip.decompress((p/(name+".txt.gz")).read_bytes()).decode().splitlines()
R=[]
for l in source("marked-input"):
    m=re.fullmatch(r"survivor (300) (\d+) (\d+) (integer|quadratic) (\(.*?\)) (\(.*?\)) (\d+) : retain",l)
    if m:
        n,a,b,s,x,y,h=m.groups()
        R.append((int(n),int(a),int(b),ast.literal_eval(x),ast.literal_eval(y),int(h),s))
assert len(R)==len(set(R))==61
ex=set()
for l in source("marked-cuts"):
    if l.startswith("row "):
        row=ast.literal_eval(l[4:])
    if l=="EXCLUDED":
        assert row not in ex
        ex.add(row)
R1=[r for r in R if r[:6] not in ex]
assert len(R1)==32 and sum(r[0]==300 for r in ex)==29
z=set(source("smallrank-closed"))
key=lambda r:f'{r[0]}-{r[1]}-{r[2]}-{r[3][0]}-{r[5]}'
R2=[r for r in R1 if key(r) not in z]
assert len(z)==19 and len(R2)==13
assert sum(r[1:3]==(34,37) for r in R2)==1
S=[r for r in R2 if r[1:3]!=(34,37)]
assert len(S)==12 and all(r[-1]=="integer" for r in S)
assert [r for r in S if r[1:3]==(47,48)]==[(300,47,48,(10,36,50),(3,47,249),72,"integer")]
for r in S:
    n,a,b,l,m,H,t=r
    assert sum(m)==n-1 and sum(x*y for x,y in zip(l,m))==b*H+a*(n-H)
    assert sum(x*x*y for x,y in zip(l,m))==b*(b+1)*H+a*(a+1)*(n-H)
    print(r)
