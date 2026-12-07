from math import comb
rows=[]
for L,B,K in ((32,488,17),(36,684,21)):
    vals=[]
    for r in (10,11,12):
        best=0
        for j in ([4] if r==12 else range(r+1)):
            k=r-j
            for e in range(0,min(L,comb(k,2))+1,2):
                if B+e>2*(max(0,k-2)*e+K*(L-e)+comb(L-e,2)):
                    continue
                for p in range(2):
                    if r*p%2: continue
                    D=8+p if r==12 else r-1-((r-1-p)%2)
                    upper=min(j*max(0,min(D,k-(k-p)%2)),k*D-2*e)
                    for q in range(j*p%2,upper+1,2):
                        best=max(best,e+q)
        vals.append(best)
    rows.append(vals)
assert rows==[[41,50,50],[42,52,50]]
print(rows)
