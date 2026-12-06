from cut1968_struct import excluded as first
import sys,json
from collections import Counter
T=str.maketrans('()','[]')
def excluded(H,L):
    q=dict(H).get(20,0)
    return 1<=q<=4 and max(dict(L))<=21 and not first(H,L)
if __name__=='__main__':
    C=Counter()
    for l in open(sys.argv[1]):
        a,b,*_=json.loads(l.translate(T))
        if excluded(a,b):C[dict(a)[20]]+=1
    print(sorted(C.items()),sum(C.values()))
