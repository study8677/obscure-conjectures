import json,sys
from collections import Counter
T=str.maketrans('()','[]')
def excluded(H,L):
    a,b=dict(H),dict(L)
    q,g,e=a.get(20,0),a.get(14,0),a.get(18,0)
    h=max(b);o,t,u=b.get(15,0),b.get(17,0),b.get(19,0)
    broad=h<=19 and o<=20 and t<=4 and t+u<=5 and u<=1
    core19=h<=19 and o<=8 and t<=5 and t+u<=5 and u<=1 and g<=33 and e<=21
    if q==0:return h<=21
    if 1<=q<=4:return h<=21
    if 5<=q<=9 and (broad or core19):
        return not (q==7 and g==61 or q==9 and g==62)
    if 10<=q<=14 and h<=17 and t<=2 and o+3*t<=19 and g<=36 and e<=15:
        return True
    if 10<=q<=12 and core19:return True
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
