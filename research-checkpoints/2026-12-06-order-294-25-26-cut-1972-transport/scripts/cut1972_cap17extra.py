import json,sys
from collections import Counter
T=str.maketrans('()','[]')
def excluded(H,L):
    a,b=dict(H),dict(L)
    q=a.get(20,0);o=b.get(15,0);t=b.get(17,0)
    return 5<=q<=9 and max(b)==17 and t<=2 and o+3*t<=19
if __name__=='__main__':
    c=Counter()
    for ln in open(sys.argv[1]):
        H,L,*_=json.loads(ln.translate(T))
        if excluded(H,L):c[dict(H)[20]]+=1
    print(sorted(c.items()),sum(c.values()))
