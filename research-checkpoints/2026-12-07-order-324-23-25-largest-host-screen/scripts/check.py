"""Exact degree, trace, integer dual, and maximum-base profile screen."""
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from collections import Counter
import base64,zlib,json,os,subprocess,sys
import host,weights2,band
from constraints import rows,rhs,nrows,nrhs,region
P=Path(__file__).resolve().parents[1];cert=P/'certificates'
Z=json.loads((cert/'census.json').read_text())
def load(k):
    g=Z[k]
    raw=zlib.decompress(base64.b64decode(''.join((cert/n).read_text().strip()for n in g['parts']),validate=True))
    assert sha256(raw).hexdigest()==g['sha256']
    return json.loads(raw)
def dot(w,b):return sum(x*y for x,y in zip(w,b,strict=True))
def compile_cuts(items,negative):
    out={};count=0
    for key,W in items:
        key=tuple(key);assert key not in out
        if negative:
            a,b,R=key;M=nrows(a,b);rhs_at=lambda N,k:nrhs(a,b,N,k,R)
            assert R in (-2,-1,1,2)
        else:
            a,b=key;M=rows(a,b);rhs_at=lambda N,k:rhs(a,b,N,k)
        e=rhs_at(0,0);d=tuple(x-y for x,y in zip(rhs_at(1,0),e,strict=True))
        k=tuple(x-y for x,y in zip(rhs_at(0,1),e,strict=True))
        t=[]
        for w in W:
            assert len(w)==len(e) and all(type(x)is int for x in w) and min(w[3:])>=0
            assert all(dot(w,v)<=0 for v in M)
            c0,c1,c2=dot(w,e),dot(w,d),dot(w,k)
            den=lcm(F(c0).denominator,F(c1).denominator,F(c2).denominator)
            t.append(tuple(int(c*den)for c in (c0,c1,c2)));count+=1
        out[key]=t
    return out,count
def apply(data,cuts,negative):
    out=[]
    for a,b,p,N,k in data:
        key=(a,b,region(k))if negative else (a,b)
        if all(c+d*N+e*k<=0 for c,d,e in cuts.get(key,())):out.append([a,b,p,N,k])
    return out
with TemporaryDirectory()as w:
    w=Path(w);exe=w/'pack'
    subprocess.run(['g++','-std=c++17','-O2',str(P/'scripts/pack.cpp'),'-o',str(exe)],check=True)
    q=Path.cwd()
    try:
        os.chdir(w)
        for lim in band.bands:
            opt=subprocess.check_output([sys.executable,'-BS',str(P/'scripts/options.py'),str(lim)])
            buf=subprocess.check_output([str(exe)],input=opt)
            (w/f'dp{lim}.txt').write_bytes(buf)
            if lim==83:(w/'dp.txt').write_bytes(buf)
        shapes=host.go()
        weights2.solve()
        W=json.loads((w/'weights2.json').read_text())
        c,n=compile_cuts(load('cone'),False);A=apply(W,c,False)
        c,m=compile_cuts(load('negative'),True);B=apply(A,c,True)
        result,cuts=band.go(B)
    finally:
        os.chdir(q)
res={'degree_shapes':len(shapes),'after_absolute_trace':len(W),'cone_duals':n,'after_cone':len(A),
     'negative_duals':m,'after_negative':len(B),'band_removed':dict(cuts),'remaining':len(result),
     'base_sizes':[min(a+b for a,b,*_ in result),max(a+b for a,b,*_ in result)],
     'smaller_sides':[min(a for a,*_ in result),max(a for a,*_ in result)],
     'sizes':dict(Counter(str(a)for a,*_ in result))}
assert all(Z[k]==v for k,v in res.items())
print(res)
print('PASS: the largest ordinary bipartite host has 20–64 sites and smaller side at most 12')
