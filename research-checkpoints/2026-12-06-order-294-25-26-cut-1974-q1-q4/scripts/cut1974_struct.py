import ast
from collections import Counter

def exclusion(H,L):
    h,l=dict(H),dict(L)
    q=h.get(20,0);b=h.get(18,0);g=h.get(14,0)
    o,t=l.get(15,0),l.get(17,0)
    if q==0 and max(l)<=17 and t<=2 and o+3*t<=19:
        return True
    if q in (1,2,3):
        return (max(l)<=(17 if q<3 else 15)
                and t<=2 and o<=14 and o+t<=(16 if q<3 else 8)
                and b<=(38,34,25)[q-1])
    return False

if __name__=='__main__':
    import sys
    full=Counter();gone=Counter()
    with open(sys.argv[1]) as stream:
        for line in stream:
            H,L,_,_=ast.literal_eval(line)
            q=dict(H).get(20,0)
            full[q]+=1
            if exclusion(H,L):gone[q]+=1
    print('all:', sorted(full.items()))
    print('excluded:',sorted(gone.items()))
    print('remaining:',sum(full.values())-sum(gone.values()))
