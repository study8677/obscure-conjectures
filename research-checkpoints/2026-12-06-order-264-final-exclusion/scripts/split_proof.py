import json,sys
fast=open(sys.argv[1],'w');aux=open(sys.argv[2],'w')
last=-1;n=m=0
for row in sys.stdin:
    i,nodes=json.loads(row)
    assert type(i) is int and i>last and isinstance(nodes,list) and nodes
    last=i
    if len(nodes)==1 and nodes[0][0] in ('m','p'):
        kind,y=nodes[0]
        assert len(y)==(16 if kind=='m' else 40)
        assert all(type(x) is int and abs(x)<2**62 for x in y)
        print(i,kind,*y,file=fast);n+=1
    else:
        aux.write(row);m+=1
print('split certificates:',n,m)
