"""Verify complete order-by-order accounting and the exact residual orbit union."""
from pathlib import Path
import sys

def check(ok, message):
    if not ok:
        raise ValueError(message)

def signature(a,b,c,d):
    return tuple(sorted((tuple(sorted((a,b))),tuple(sorted((c,d))))))

def orbit(a,b,c,d):
    return {signature(*((u+s)%235 for u in (a,b,c,d))) for s in range(235)}

def main(log):
    E = [orbit(0,2,97,219),orbit(0,2,18,140)]
    check(len(E[0]) == len(E[1]) == 235 and E[0].isdisjoint(E[1]), "bad orbit counts")
    count = {-1:0,0:0,1:0}
    n = 3
    pending = set()
    last = set()
    for line in Path(log).read_text().splitlines():
        t = line.split()
        if len(t)==6 and t[0]=='unresolved':
            k,a,b,c,d = map(int,t[1:])
            check(k==n==235 and a==0 and 0<b<235 and 0<c<d<235,
                  f"unexpected unresolved representative at order {n}: {line}")
            p = signature(a,b,c,d)
            check(p not in pending, "duplicate representative")
            pending.add(p)
        else:
            check(len(t)==8 and t[0]=='order' and t[2::2]==['disjoint','separated','unresolved'],
                  f"invalid log record: {line}")
            k,D,S,U = map(int,t[1::2])
            check(k==n and n<=235, f"invalid order {n}: {line}")
            check(D>=0 and S>=0 and U==len(pending), "bad exact replay counts")
            check(D+S+U==(n-1)*(n-2)*(n-3)//3, f"incomplete coverage at {n}")
            count[-1]+=D; count[0]+=S; count[1]+=U
            last,pending=pending,set()
            n+=2
    check(n==237 and not pending, "incomplete log")
    full = E[0]|E[1]
    expected = {p for p in full if any(0 in chord for chord in p)}
    check(last==expected and count[1]==len(last)==8, "wrong set of residual pairs")
    print(f"PASS exact interval census: {count[-1]:,} nontransverse; {count[0]:,} separated; 8 at n=235")
    print("PASS orbit accounting: 235 + 235 distinct possible circle pairs")

if __name__=='__main__':
    if len(sys.argv)!=2:
        raise SystemExit("usage: verify-integer-count.py INTEGER_REPLAY.log")
    main(sys.argv[1])
