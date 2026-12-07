from itertools import combinations
def code(n,k,colors,same,cross):
    V=[(sum(1<<i for i in a),c)for a in combinations(range(n),k)for c in range(colors)]
    def ok(u,v):
        a,s=u;b,t=v
        if a==b:return False
        return (a&b).bit_count() in (same if s==t else cross)
    A=[sum(1<<j for j,v in enumerate(V)if ok(u,v))for u in V]
    incumbent=0;nodes=0;winner=[]
    def ordering(C):
        color=0;order=[];bound=[]
        while C:
            color+=1;unused=C
            while unused:
                b=unused&-unused;v=b.bit_length()-1
                order.append(v);bound.append(color)
                C^=b;unused&=~(b|A[v])
        return order,bound
    def go(P,C):
        nonlocal incumbent,nodes,winner
        nodes+=1
        if len(P)>incumbent:incumbent=len(P);winner=P
        L,B=ordering(C)
        for v,b in zip(reversed(L),reversed(B),strict=True):
            if len(P)+b<=incumbent:return
            go(P+[v],C&A[v]);C^=1<<v
    go([0],A[0])
    return incumbent,nodes,[V[i]for i in winner]
if __name__=='__main__':
 print(4,code(8,4,2,{1,2},{2,3}),flush=True)
 print(3,code(8,3,3,{0,1},{1,2}),flush=True)
