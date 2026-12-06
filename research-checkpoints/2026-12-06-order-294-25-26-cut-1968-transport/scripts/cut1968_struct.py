import json,sys
from collections import Counter
T=str.maketrans('()','[]')
def excluded(H,L):
    a,b=dict(H),dict(L)
    q,g,e=a.get(20,0),a.get(14,0),a.get(18,0)
    h=max(b);o,t,u=b.get(15,0),b.get(17,0),b.get(19,0)
    if q==0:return h<=21
    if q==1:return h<=19
    if 2<=q<=4:
        return h<=17 or (h<=19 and o<=20 and t<=4 and t+u<=5 and u<=1)
    if 5<=q<=9:
        return h<=19 and o<=20 and t<=4 and t+u<=5 and u<=1
    if 10<=q<=14 and h<=17 and t<=2 and o+3*t<=19 and g<=36 and e<=15:
        return True
    if q==10 and g<=28 and e<=17 and h<=19 and o<=1 and not t and u<=1:
        return True
    return q==15 and e==0 and g<24 and h<=13
if __name__=='__main__':
    full=Counter();gone=Counter()
    for s in open(sys.argv[1]):
        a,b,*_=json.loads(s.translate(T))
        q=dict(a).get(20,0);full[q]+=1
        if excluded(a,b):gone[q]+=1
    print('all:',sorted(full.items()))
    print('excluded:',sorted(gone.items()))
    print('remaining:',sum(full.values())-sum(gone.values()))
