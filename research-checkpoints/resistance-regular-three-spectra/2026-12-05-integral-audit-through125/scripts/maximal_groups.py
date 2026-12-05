import sys,json
from collections import defaultdict
import certify_frames as cf
K='112_11_12_4';cf.CASES[K]=(4,112,11,12,2,8,14,24,88,72,1,1)
r=4
def groups(B):
 G,D,V,W=B
 A=[[(-1)**(i+j)*cf.det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
 Z=[tuple(cf.ip(a,w)%D for a in A) for w in V]
 cls=defaultdict(list)
 for i,z in enumerate(Z):cls[z].append(i)
 zero=(0,)*r;todo=[frozenset([zero])];seen=set(todo);maximal=[]
 for H in todo:
    extended=False
    for q,indices in cls.items():
        if q in H or any(cf.ip(v,V[indices[0]])%D for v in H):continue
        T=H
        while True:
            U=T|{tuple((x+y)%D for x,y in zip(w,q)) for w in T}
            if U==T:break
            T=U
            if len(T)**2>D:break
        if D%(len(T)**2):continue
        extended=True
        if T not in seen:seen.add(T);todo.append(T)
    if not extended:maximal.append(tuple(i for i,z in enumerate(Z) if z in H))
 return sorted(set(maximal))
