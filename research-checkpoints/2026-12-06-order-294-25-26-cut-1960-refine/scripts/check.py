import json,sys
from pathlib import Path
from refinement import layouts,matrix,low_hist
forms={}
for l in Path(sys.argv[1]).read_text().splitlines():
 j,k,Y=json.loads(l);assert (j,k)not in forms;forms[j,k]=Y
for j,(a,b) in enumerate(layouts):
 A,B,E,F,P=matrix(a,b);fs=[(L,w)for n,L,w in F if n<=3]
 C=A+[L for L,w in fs]
 for k,h in enumerate(low_hist):
  d=B+list(h)+[w for L,w in fs];Y=forms.pop((j,k))
  assert len(dict(Y))==len(Y)
  assert all(type(i)is int and type(v)is int and 0<=i<len(C) and (i<E or v>=0)for i,v in Y)
  assert sum(d[i]*v for i,v in Y)<0
  assert all(sum(C[i][l]*v for i,v in Y)>=0 for l in range(len(P)))
assert not forms
print('2 histograms times 4 layouts: eight exact individual-component certificates')
