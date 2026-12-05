from certify_frames import data,det,ip
from collections import defaultdict
LABEL='192_21_22_4'
def supports(line,details=False):
    G,D,V,W=data(LABEL,line);r=4
    A=[[(-1)**(i+j)*det([q[:j]+q[j+1:] for k,q in enumerate(G) if k!=i])
        for j in range(r)] for i in range(r)]
    Y=[tuple(ip(v,row)%D for row in A) for v in V]
    zero=(0,)*r
    classes=defaultdict(list)
    for j,v in enumerate(Y):classes[v].append(j)
    gens=[g for g in classes if g!=zero]
    seen={frozenset([zero])};todo=list(seen);maximals=[]
    for H in todo:
        grew=False
        for h in gens:
            if h in H:continue
            if any(ip(g,V[classes[h][0]])%D for g in H):continue
            t=frozenset(H|{tuple((v+w)%D for v,w in zip(g,h))for g in H})
            while len(t)>len(H) and len(t)*len(t)<=D:
                nxt=t|{tuple((v+w)%D for v,w in zip(g,h))for g in t}
                if nxt==t:break
                t=frozenset(nxt)
            if len(t)*len(t)>D or D%(len(t)*len(t)):continue
            grew=True
            if t not in seen:seen.add(t);todo.append(t)
        if not grew:maximals.append(H)
    if details:return G,D,V,W,Y,seen,maximals
    return [tuple(j for j,g in enumerate(Y) if g in H) for H in maximals],len(seen),[len(H)for H in maximals]
