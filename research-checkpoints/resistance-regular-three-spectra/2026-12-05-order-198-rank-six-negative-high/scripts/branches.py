# Exploratory exact certificate tree: only the finder uses floating-point LP.
import json,sys
from pathlib import Path
import certify_frames as cf
key='198_15_16_6'
cf.CASES[key]=(6,198,15,16,3,11,18,90,108,120,1,3)
def setup(line):
 G,D,V,W=cf.data(key,line)
 r=6
 A=[[(-1)**(i+j)*cf.det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
 Q=[tuple(cf.ip(v,a) for a in A) for v in V]
 conf=[tuple(j for j,w in enumerate(V) if cf.ip(av,w)<-D) for av in Q]
 lower=[(3 if W[i] else 1) if i<6 else 0 for i in range(len(V))]
 upper=[24 if w else 60 for w in W]
 return (G,D,V,W),conf,lower,upper
def system(data,lo,hi):
 V=data[2]
 E,U,K=cf.constraints(key,data)
 old=[(3 if data[3][i] else 1) if i<6 else 0 for i in range(K)]
 for i in range(K):
  if lo[i]!=old[i]:U.append(({i:-1},old[i]-lo[i]))
  U.append(({i:1},hi[i]-old[i]))
 return E,U,K
def verify(line,cert):
 data,conf,lo0,hi0=setup(line);W=data[3]
 def recurse(w,lo,hi):
  tag,*args=w
  if tag=='F':
   assert len(args)==1 and cf.verify(system(data,lo,hi),args[0])
   return
  i,val,a,b=args
  assert type(i) is int and 0<=i<len(lo) and type(val) is int
  if tag=='B':assert val==0 and lo[i]==0
  else:assert tag=='I' and lo[i]<=val<hi[i]
  h=hi.copy();h[i]=val
  l=lo.copy();l[i]=3 if tag=='B' and W[i] else val+1
  h2=hi.copy()
  if tag=='B':
   for j in conf[i]:h2[j]=0
  recurse(a,lo,h)
  recurse(b,l,h2)
 recurse(cert,lo0,hi0)

