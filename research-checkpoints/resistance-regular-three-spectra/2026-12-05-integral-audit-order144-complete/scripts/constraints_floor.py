import certify_frames as cf
LABEL='144_15_16_5'
cf.CASES[LABEL]=(5,144,15,16,2,12,18,68,76,320,2,5)
def constraints(base,chosen):
    E,U,n=cf.constraints(LABEL,base,chosen)
    if not chosen:return E,U,n
    G,D,V,W=base; K=len(V); r=5
    adj=[[(-1)**(i+j)*cf.det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
    for s,i in enumerate(chosen):
        av=[cf.ip(V[i],a) for a in adj]
        for j,v in enumerate(V):
            if (W[i] or W[j]) and cf.ip(av,v)==-3*D:
                U.append(({(s+1)*K+j:1},0))
    return E,U,n
