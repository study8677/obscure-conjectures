import ast
from collections import Counter
from cut1974_struct import exclusion

def excluded(H,L):
    h,l=dict(H),dict(L)
    q=h.get(20,0);o=l.get(15,0);t=l.get(17,0)
    return 1<=q<=4 and max(l)<=17 and t<=2 and o+3*t<=19

if __name__=='__main__':
    import sys
    counts=Counter()
    with open(sys.argv[1]) as f:
        for ln in f:
            H,L,_,_=ast.literal_eval(ln)
            if excluded(H,L) and not exclusion(H,L):counts[dict(H)[20]]+=1
    print(sorted(counts.items()),sum(counts.values()))
