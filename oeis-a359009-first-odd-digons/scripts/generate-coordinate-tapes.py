"""Reproduce exact dyadic vertex tapes from the checked half-angle seed.
Every generated bound is independently replayed in Lean."""
import re, sys, json
from math import isqrt
from pathlib import Path
S=1<<97
Q=1<<49
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
    p=[x*y for x in a for y in b]
    return min(p)//S,-((-max(p))//S)
def vm(a,b):
    return sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))
def down(a):
    return a[0]//Q,-((-a[1])//Q)
def phase(l,h,n):
    a=(l,h)
    dlo,dhi=sub((S,S),mul(a,a))
    y=isqrt(S*dlo),isqrt(S*dhi)+1
    step=vm((a,y),(a,y))
    v=((S,S),(0,0))
    out=[]
    for i in range(n):
        out.append((down(v[0]),down(v[1])))
        v=vm(v,step)
    return y,out
def main(p):
    tapes={}
    for f in p.glob('PhaseBracket[0-9]*.lean'):
        for ns,l,h in re.findall(r'def lower(\d+) : Int := (\d+)\ndef upper\1 : Int := (\d+)',f.read_text()):
            n=int(ns)
            y,t=phase(int(l),int(h),n)
            if max(u-l for w in t for l,u in w)>2:
                raise ValueError(f'coordinate rounding too loose for {n}')
            tapes[n]=dict(src=f.stem,imag=y,tape=t)
    assert sorted(tapes)==list(range(3,236,2))
    print(json.dumps(tapes,separators=(',',':')))
if __name__=='__main__':
    main(Path(sys.argv[1]))
