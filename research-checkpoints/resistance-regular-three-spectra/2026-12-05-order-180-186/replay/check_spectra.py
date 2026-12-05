"""Check that exact certificates and simple-projector cases cover each spectrum."""
from simple_screen import records,test
from certify_frames import CASES
from pathlib import Path
expected = set(Path("START_180.list").read_text().split())
expected |= set(Path("START_184_188.list").read_text().split()) - {"187_31_32_2"}
expected |= {"180_23_25_4","180_24_25_4","180_26_28_4","180_27_28_4","180_30_31_4","182_36_37_2"}
left=set(expected)
rejected=0
for n,d,e,roots,m,h in records():
 if not 180<=n<=186: continue
 x,y,z=roots
 if test(n,d,e,roots,m,h) is not None:
  assert m[0]==1
  rejected+=1
  continue
 c=f"{n}_{d}_{e}_{m[0]}"
 left.remove(c)
 r,nn,dd,ee,xx,yy,zz,lo,hi,scale,F,mh=CASES[c]
 assert (r,nn,dd,ee,xx,yy,zz,lo,hi)==(m[0],n,d,e,x,y,z,n-h,h)
 assert scale==F*(y-x)*(z-x)
assert not left,left
assert rejected==13,rejected
print("Spectral candidates accounted for: 13 simple exclusions;",len(expected),"Gram cases.")
