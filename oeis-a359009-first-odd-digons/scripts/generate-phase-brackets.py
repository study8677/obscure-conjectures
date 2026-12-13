"""Generate proposed dyadic phase brackets; Lean checks every determinant sign."""
from pathlib import Path
import sys

S=1<<96

def above(n,a):
    x,y=1,a
    for i in range(n):
        if x<=0:
            return False
        x,y=y,a*y-(S*S)*x
    return True

def bounds(n):
    l,h=0,2*S
    if above(n,l) or not above(n,h):
        raise ValueError("invalid initial bracket")
    while h-l>1:
        mid=(l+h)//2
        if above(n,mid):
            h=mid
        else:
            l=mid
    return l,h

def main(out):
    out.mkdir(parents=True,exist_ok=True)
    order=list(range(3,236,2))
    names=[]
    for first in range(0,len(order),8):
        ns=order[first:first+8]
        name=f'PhaseBracket{ns[0]}'
        names.append(name)
        s='import ScaledPhaseBracket\n\nnamespace A359009.'+name+'\nopen ScaledPhaseBracket\n'
        for n in ns:
            l,h=bounds(n)
            s+=f'''def lower{n} : Int := {l}
def upper{n} : Int := {h}
theorem checked{n} :
    judge {S} lower{n} {n-1}=false ∧ judge {S} upper{n} {n-1}=true := by
  decide +kernel
'''
        (out/(name+'.lean')).write_text(s+f'\nend A359009.{name}\n')
    (out/'AllPhaseBrackets.lean').write_text(''.join(f'import {m}\n' for m in names))

if __name__=='__main__':
    main(Path(sys.argv[1]))
