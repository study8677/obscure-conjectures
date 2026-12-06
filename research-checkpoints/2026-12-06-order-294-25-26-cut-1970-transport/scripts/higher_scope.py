from cut1970_struct import excluded as first
import json,sys
from collections import Counter
T=str.maketrans('()','[]')
def excluded(H,L):
    a,b=dict(H),dict(L)
    q=a.get(20,0);g=a.get(14,0);e=a.get(18,0);t=b.get(17,0)
    return (10<=q<=14 and g<=36 and e<=15 and max(b)<=17
            and t<=2 and b.get(15,0)+3*t<=19 and not first(H,L))
if __name__=='__main__':
    M={}
    for q in (10,12,14):
        M[q]=[g for g in {13*u+12*w for u in range(6)for w in (0,2,3,4,5)}
              if g+q<=68 and (113+q-2*g)%11==0 and 113+q-2*g>=0 and 0<=9+g-2*q]
    assert M=={10:[],12:[24],14:[36]}
    assert 13+77>85 and 20+55+14>85
    S=Counter()
    for l in open(sys.argv[1]):
        a,b,*_=json.loads(l.translate(T))
        if excluded(a,b):S[dict(a)[20]]+=1
    print(sorted(S.items()),sum(S.values()))
