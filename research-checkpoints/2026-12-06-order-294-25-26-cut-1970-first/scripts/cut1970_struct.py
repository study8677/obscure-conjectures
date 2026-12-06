import json,sys
from collections import Counter
T=str.maketrans('()','[]')
def excluded(H,L):
    a,b=dict(H),dict(L)
    q,g,e=a.get(20,0),a.get(14,0),a.get(18,0)
    o,t,u=b.get(15,0),b.get(17,0),b.get(19,0)
    h=max(b)
    if q<=4 and h<=19 and u<=1 and t+u<=5 and (not q or t<=4) and o<=20:
        return True
    if h>17 or t>2 or o+3*t>19:
        return False
    if q<=9:
        return q!=7 or g!=60
    return 10<=q<=12 and g<=23 and e<=13

if __name__=='__main__':
    full=Counter();gone=Counter()
    for s in open(sys.argv[1]):
        a,b,*_=json.loads(s.translate(T))
        q=dict(a).get(20,0);full[q]+=1
        if excluded(a,b):gone[q]+=1
    print('all:',sorted(full.items()))
    print('excluded:',sorted(gone.items()))
    print('remaining:',sum(full.values())-sum(gone.values()))
