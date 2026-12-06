import ast,re,sys
from pathlib import Path
base=Path(sys.argv[1])
read=lambda sub,f:(base/sub/'certificates'/f).read_text().splitlines()
screen,cut,small=('2026-12-06-'+v for v in ('orders-241-245-screens','order-243-seventeen-cut-exclusions','order-243-twelve-exclusions'))
def label(n,d,h,roots,mults,H):
    return f'{n}-{d}-{h}-{roots[0]}-{H}'
rows=[]
for line in read(screen,'roster.txt'):
    if line.startswith('survivor 243 '):
        m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer (\([^)]*\)) (\([^)]*\)) (\d+)',line)
        assert m
        n,d,h,a,b,H=m.groups()
        rows.append((int(n),int(d),int(h),ast.literal_eval(a),ast.literal_eval(b),int(H)))
assert len(rows)==46
relevant=[r for r in rows if r[4][0]!=1]
got={'rank-one':{label(*r) for r in rows if r[4][0]==1}}
got['cuts']={label(*ast.literal_eval(s[4:])) for s in read(cut,'cuts.txt') if s.startswith('row ')}
got['further']=set(read(small,'keys.txt'))|{'243-32-34-4-125','243-23-24-3-159'}
got['final']={'243-33-34-5-11'}
assert len(relevant)==30 and {k:len(v) for k,v in got.items()}=={'rank-one':16,'cuts':17,'further':12,'final':1}
assert len({label(*r) for r in rows})==46
assert set.union(*got.values())=={label(*r) for r in rows}
for group,keys in got.items():
    for key in sorted(keys):print(group,key)
