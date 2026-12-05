from fractions import Fraction as F
from math import comb

def simple_no_cross(A,B):
 k=28-A-B
 e=comb(A-1,2)+comb(B-1,2)
 need=422-15*k-2*e
 cap=(A-1)*min(k,20-A)+(B-1)*min(k,20-B)
 assert cap<need
 print('no-cross edge',A,B,'mixed lower',need,'upper',cap)

def main():
 # Edges without a crossing high triangle and with no attachments.
 for A,B in ((4,10),(6,12),(3,11),(5,11),(5,13)):
  simple_no_cross(A,B)
 for A,B in ((8,10),(9,9),(8,12)):
  k=28-A-B
  upper=comb(A-1,2)+comb(B-1,2)+A-1
  assert upper<211-F(k,2)-14*k
  print('general edge',A,B,'high-triangle contradiction')
 even=[(p,s,t,5*p+3*s+4*t) for p in range(1,7) for s in range(10,21) for t in range(1,16)
       if 5*p+3*s+4*t<=60 and p+t>=6 and 0<6*s-10*p<=8*t]
 assert even==[(2,10,5,60)]
 print('even mixed counts',even)
 assert 6*10-10*2==8*5 # no 8-to-8 edge
 for a,b in [(8,5),(7,6),(8,6)]:assert b*(8+a-10)>25
 # Odd without degree-five hosts, after integrality/spectral exclusions.
 odd=[]
 for n in (10,12):
  for n9 in range(7):
   for n11 in range(7-n9):
    r=n-n9-n11;p=n9+n11
    if not p or n9 and r<9 or n11 and r<11:continue
    M=(9*n9+11*n11+7*r)//2
    odd.append((n9,n11,r,M,60-M))
 print('odd mixed counts and remainders',odd)
 assert sorted(odd)==[(0,1,11,44,16),(1,0,9,36,24),(1,0,11,43,17),(2,0,10,44,16),(3,0,9,45,15)]
 print('outside heavy-light component sizes allowed by previous screens: 13,16,17')
 # K17 norm and parity constraints. Integer support size s in the other odd base.
 allowed=[]
 for r in range(1,18):
  for s in range(4):
   if (s+r)%2==0 and F(r)-F(r*r,18)+s<=3:allowed.append((r,s))
 assert allowed==[(1,1),(2,0),(16,0),(17,1)]
 assert 16+9<2*(206-comb(16,2))-14*10
 print('K17 projection pairs',allowed,'mixed upper',16+9,'lower',32)
 # CP16: its half selectors cannot also touch the nonbipartite 12-host component.
 assert F(9,4)+1>3 and 1*F(3,4)<1
 # Frame identity on the span: F²=32F−192I+80 uuᵀ/8.
 assert all(x*x==32*x-192+(80 if x==28 else 0) for x in (8,24,28))
 assert 20*22-384==56 and 160//8==20
 print('CP16 cross-zero frame identity contradicts 20 at every other high')
 print('EXCLUDED')
if __name__=='__main__':main()
