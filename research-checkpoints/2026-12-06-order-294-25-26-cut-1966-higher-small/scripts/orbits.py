from pathlib import Path
S=Path(__file__).with_name('e7star15.py').read_text()
exec(S[:S.index('full=(1<<15)')])
def pmask(v):return min(v,tuple(x-y for x,y in zip(a,v)))
ind={p[0]:i for i,p in enumerate(pairs)}
P=[]
for r in E:
 if dot(r,a):continue
 p=[ind[pmask(tuple(x-dot(v,r)//4*y for x,y in zip(v,r)))]for v,_ in pairs]
 assert sorted(p)==list(range(16))
 P.append(p)
def orb(m):
 marks={sum(1<<i for i in I)for I in combinations(range(16),16-m)}
 reps=[]
 while marks:
  x=min(marks); marks.remove(x); B=[x]
  for v in B:
   for p in P:
    t=sum(1<<p[i]for i in range(16)if v>>i&1)
    if t in marks:marks.remove(t);B.append(t)
  reps.append((x,len(B)))
 return reps
if __name__=='__main__':
 for m in (15,13,11,9,7):
  print(m,orb(m),flush=True)
