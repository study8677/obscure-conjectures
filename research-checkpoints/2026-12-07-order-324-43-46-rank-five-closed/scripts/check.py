from itertools import combinations, product

def main():
    c,l,h,nl,nh=48,43,46,22,302
    rmin=31
    assert c-h==2 and c-l==5 and rmin>4*(c-l)
    assert 46 not in (0,6,36,48)
    pairs=list(product((0,1),repeat=2))
    assert all(a==b for a,b in pairs if (a-b)%2==0)
    print('half-coordinate budget and 4 petal bit patterns checked')
    examined=0
    for n in range(1,6):
        edges=list(combinations(range(n),2))
        for use in product((0,1),repeat=len(edges)):
            graph=[[] for i in range(n)]
            selected=[x for x,u in zip(edges,use) if u]
            for v,w in selected:graph[v].append(w);graph[w].append(v)
            sign={0:1}; todo=[0]; odd=False
            while todo:
                v=todo.pop()
                for w in graph[v]:
                    if w not in sign:
                        sign[w]=-sign[v];todo.append(w)
                    elif sign[w]==sign[v]:
                        odd=True
            if len(sign)!=n or not odd:continue
            for k in (-5,-1,0,1,5):
                proposal=[24+k*sign[v] for v in range(n)]
                assert all(proposal[v]+proposal[w]==48 for v,w in selected)==(k==0)
            degree=[len(w) for w in graph]
            for m,(v,w) in enumerate(selected):
                d=sum(len(set(a)&{v,w})==1 for i,a in enumerate(selected) if i!=m)
                assert d==degree[v]+degree[w]-2
            examined+=1
    print(examined,'small connected nonbipartite bases checked')
    assert all(x<=x*x for x in range(-2,3))
    assert all(24*r>2*n+nl*(c-l) for r in range(rmin,45) for n in range(nh+1))
    print('weighted degree sum:',24*rmin,'>',2*nh+nl*(c-l))
if __name__=='__main__':
    main()
