import ast,sys
from collections import Counter
def excluded(H,L):
    h,l=dict(H),dict(L)
    return 5<=h.get(20,0)<=8 and max(l)<=15 and l.get(15,0)<=19
if __name__=='__main__':
    c=Counter()
    for line in open(sys.argv[1]):
        H,L,*_=ast.literal_eval(line)
        if excluded(H,L):c[dict(H)[20]]+=1
    print(sorted(c.items()),sum(c.values()))
