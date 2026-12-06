import json,sys
from collections import Counter
from cut1970_struct import excluded as first
T=str.maketrans('()','[]')
def excluded(H,L):
    a,b=dict(H),dict(L)
    q,g=a.get(20,0),a.get(14,0)
    o,t,u=b.get(15,0),b.get(17,0),b.get(19,0)
    return (5<=q<=9 and (q!=7 or g!=60) and max(b)<=19 and o<=20
            and t<=4 and t+u<=5 and u<=1 and not first(H,L))
if __name__=='__main__':
    c=Counter()
    for l in open(sys.argv[1]):
        a,b,*_=json.loads(l.translate(T))
        if excluded(a,b):c[dict(a)[20]]+=1
    print(sorted(c.items()),sum(c.values()))
