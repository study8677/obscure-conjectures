from cut1972_struct_fast import excluded as first
import json,sys
from collections import Counter
T=str.maketrans('()','[]')
def excluded(H,L):
    a,b=dict(H),dict(L)
    return (a.get(20,0)<=4 and max(b)<=19 and b.get(19,0)<=1
            and b.get(17,0)+b.get(19,0)<=5 and (not a.get(20,0) or b.get(17,0)<=4) and b.get(15,0)<=20 and not first(H,L))
if __name__=='__main__':
    C=Counter()
    for line in open(sys.argv[1]):
        H,L,*_=json.loads(line.translate(T))
        if excluded(H,L):C[dict(H).get(20,0)]+=1
    print(sorted(C.items()),sum(C.values()))
