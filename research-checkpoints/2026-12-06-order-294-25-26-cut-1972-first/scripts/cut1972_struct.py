import json
T=str.maketrans("()","[]")
from collections import Counter

def excluded(H,L):
    h,b=dict(H),dict(L)
    q=h.get(20,0);z=max(b);o=b.get(15,0);t=b.get(17,0);u=b.get(19,0)
    small=z<=17 and t<=2 and o+3*t<=19
    if q==0:
        return small or (z<=19 and u<=1 and t<=3 and o<=12)
    if 1<=q<=4:
        return small
    return 5<=q<=9 and z<=15 and o<=19

if __name__=='__main__':
    import sys
    full=Counter();removed=Counter()
    for s in open(sys.argv[1]):
        H,L,*_ = json.loads(s.translate(T))
        q=dict(H).get(20,0)
        full[q]+=1
        if excluded(H,L):removed[q]+=1
    print('all:',sorted(full.items()))
    print('excluded:',sorted(removed.items()))
    print('remaining:',sum(full.values())-sum(removed.values()))
