from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
D=[]
def pack(r,p,m):return D[(r*9+p)*222+m]
def cap_side(a,b,p):
    return max(j*b+(a-j)*min(b,8 if j==p else 9)for j in range(min(a,p)+1))
def rcap(a,b):
    return min(b,int(23*F(a+b-1,a+b)+F(b*b,3*(a+b)**2)))
def bounds(a,b,p,N):
    da,db=rcap(a,b),rcap(b,a)
    for A in range((N+a-1)//a,da+1):
     if N>cap_side(a,A,p):continue
     for B in range((N+b-1)//b,db+1):
        if N>cap_side(b,B,p):continue
        if N>B*min(A,145//B)+(a-B)*A:continue
        if N>A*min(B,145//A)+(b-A)*B:continue
        yield A,B
def go():
 global D
 D=list(map(int,Path("dp.txt").read_text().split()));assert len(D)==83*9*222
 rows=[];pre=0
 for v in range(20,84):
  r=v-1
  for a in range(2,v//2+1):
     b=v-a
     C=F(a*b,v)
     if C>12:continue
     m0=min(a*b,isqrt(145*a*b),int(F(1863)*C/(81-C)))
     for p in range(min(8,r)+1):
        m=min(m0,cap_side(a,rcap(a,b),p),cap_side(b,rcap(b,a),p),(9*r+14*p)*81//161)
        if not p:m=min(m,int(9*C),9*r//2)
        for N in range(v-1,m+1):
            if int(C*10**6)+pack(82-r,8-p,221-N)>12000000:continue
            pre+=1
            if not any(bounds(a,b,p,N)):continue
            rows.append((a,b,p,N))
 print('pre',pre,'surv',len(rows),flush=True)
 for a in sorted({x[0]for x in rows}):
  z=[r for r in rows if r[0]==a]
  print(a,len(z),'b',min(r[1]for r in z),max(r[1]for r in z),'N',min(r[3]for r in z),max(r[3]for r in z),flush=True)
 Path('profiles.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
 return rows
