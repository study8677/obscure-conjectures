"""Apply the same valid integer rank-one projector test to every simple integral root."""
from rank_one_integral_support import screen
import sys,ast,re
def source(paths):
 seen=set()
 for f in paths:
  for s in open(f):
   m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)\n',s)
   if not m:continue
   n,d,e=map(int,m.groups()[:3]);r,ms=map(ast.literal_eval,m.groups()[3:5]);H=int(m[6])
   row=(n,d,e,r,ms,H)
   if row not in seen:
    seen.add(row)
    yield row
for row in sorted(source(sys.argv[1:])):
 n,d,e,roots,ms,H=row
 if n>146:continue
 for i,j in enumerate(roots):
  if ms[i]!=1:continue
  other=[v for k,v in enumerate(roots) if k!=i]
  A=sum(other);B=other[0]*other[1]
  flag,extra=screen(n,d,e,j,A,B,1,H)
  if flag!='KEPT':
   print(row,flag,j,extra)
   break
 else:
  print(row,'RETAIN')
