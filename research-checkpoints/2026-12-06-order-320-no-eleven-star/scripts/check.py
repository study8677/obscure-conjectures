from fractions import Fraction as F
from itertools import combinations_with_replacement

def check(h):
    a,b,c,pH,pL,M,hh=(4,32,40,22,18,19,30) if h==38 else (4,40,48,28,24,25,38)
    w=11;k=c-w-1;C=F(320,c);ci=F(w,w+1);nu=ci*ci*F(pH,b-a)
    D=ci-ci*ci/C-nu;U=3-1/C-F(pL,b-a)
    assert a*pH-3*k==4 and D>0
    options={}
    for r in range(1,w+1):
        al=[x for x in range(M-4,M+1)
            if r-F(r*r,w)+(F(r,w+1)-ci/C-ci*F(x,b-a))**2/D<=U]
        if al:options[r]=M-max(al)
    assert options==({8:0,9:0,10:0,11:0} if h==38 else {8:4,9:0,10:0,11:0})
    K=w*k;S=w*(w-1)*(hh-(w-2));budget=w*4
    survivors=0
    for f8 in range(K//8+1):
     for f9 in range((K-8*f8)//9+1):
      for f10 in range((K-8*f8-9*f9)//10+1):
       rem=K-8*f8-9*f9-10*f10
       if rem%11:continue
       f11=rem//11
       if sum(r*(r-1)*f for r,f in zip(range(8,12),(f8,f9,f10,f11)))!=S:continue
       if sum(r*options[r]*f for r,f in zip(range(8,12),(f8,f9,f10,f11)))>budget:continue
       survivors+=1
    assert survivors==0
    print(f'row {h-1}/{h}; permitted masks and extra costs per hit {options}; incidence {K}; coactivation {S}; zero solutions')
    H=72 if h==38 else 60;Bmax=23 if h==38 else 29
    W=[z for z in combinations_with_replacement(range(13,Bmax+1,2),4) if sum(z)==H]
    assert H<6*13 and H>2*Bmax
    print('  remaining component size profiles:',W)
for h in (38,46):check(h)
