"""Exact seven-side incidence inequalities and replay of earlier profile generation."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys
root=Path(__file__).resolve().parents[1]
old=root.parent/'2026-12-07-order-324-41-43-sevenside-weight-nine'/'scripts'
with TemporaryDirectory()as tmp:
    tmp=Path(tmp);exe=tmp/'collect';prof=tmp/'profiles'
    opt=subprocess.check_output([sys.executable,'-BS',str(old/'options.py')])
    subprocess.run(['g++','-O2','-std=c++17',str(old/'collect.cpp'),'-o',str(exe)],check=True)
    prof.write_bytes(subprocess.check_output([str(exe)],input=opt))
    rows=subprocess.check_output([sys.executable,'-BS',str(root/'scripts/prior_profiles.py'),str(prof)],text=True)
data=[tuple(map(int,x.split()))for x in rows.splitlines()]
assert len(data)==len(set(data))
# Test the exact gains used in the neighborhood inequality.
for q in range(5,34):
    for r in range(2,44//q+1):
        assert q*(r-1)>=r-1
    for r in range(3,44//q+1):
        assert q*(r-1)-8>=2*(r-2)
caps=[[d,max(q for q in range(5,34)if q+d+(q*d+6)//7<=21)]for d in range(1,8)]

def adjust(x,p):return x-(x-p)%2
def cases(s,N,safe):
    for parity in (0,1):
        if N%2!=parity or s*parity%2!=parity:continue
        a=safe+(parity-safe)%2
        b=adjust(safe-1,parity)
        for q in range(1,s+1):
            if q>=5 and q+a+(q*a+6)//7>21:continue
            P=adjust(min(s,35,21-q-a if q>=5 else 35),parity)
            Q=adjust(min(s,35,s-q+1),parity)
            for h in range(8):
                G=h*min(P,q)+(7-h)
                if q*a>G:continue
                if min(h*P+(7-h)*Q,b*(s-q)+G)>=N:
                    yield parity,q,h
left=[(s,p,N,safe)for s,p,N,safe in data if any(cases(s,N,safe))]
z={'earlier_k9_profiles':len(data),'remaining_profiles':len(left),'safe_degree_caps':caps}
assert z==json.loads((root/'certificates/census.json').read_text())
assert not left
print(z)
print('PASS: the seven-side ordinary bipartite host family is excluded')
