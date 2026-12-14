#!/usr/bin/env python3
"""Exact arithmetic census for order 1155, separate from the Lean proof."""
from __future__ import annotations
from pathlib import Path
from math import isqrt, atan2, pi, tau, acos
import argparse, hashlib, json, sys
p=argparse.ArgumentParser()
p.add_argument('--baseline',type=Path,default=Path(__file__).resolve().parent.parent)
p.add_argument('--output',type=Path,default=Path('normalized-shell-rebuilt.json'))
p.add_argument('--verify-certificate',type=Path,help='Replay saved cuts and witnesses without floating search')
p.add_argument('--start',type=int,default=1)
p.add_argument('--stop',type=int,default=577)
a=p.parse_args()
if not __debug__: raise RuntimeError("do not disable assertions")
sys.path.insert(0,str(a.baseline/'scripts'))
from verify_certificate import verify
baseproof=verify()
r=json.loads((a.baseline/'certificates'/'n1155-root-recurrence.json').read_bytes())
S=r['scale']; n=r['N']; lim=n//2
assert n==1155 and 1<=a.start<=a.stop<=lim
v=list(map(lambda box:tuple(map(tuple,box)),r['rows'][:n]))
def neg(x):return -x[1],-x[0]
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return plus(x,neg(y))
def step_down(a,b): return a//b
def step_up(a,b): return -((-a)//b)
def mul(x,y):
    z=[a*b for a in x for b in y]
    return min(z)//S,step_up(max(z),S)
def sq(x):
    a,b=x
    lo=0 if a<=0<=b else min(a*a,b*b)
    return lo//S,step_up(max(a*a,b*b),S)
def intmul(x,k):
    assert k>=0
    return k*x[0],k*x[1]
def div(x,y):
    assert y[0]>0
    return min(a*S//b for a in x for b in y),max(step_up(a*S,b) for a in x for b in y)
def sqrt(x):
    assert x[0]>=0
    a,b=isqrt(x[0]*S),isqrt(x[1]*S)
    return a,b+(b*b<x[1]*S)
def cmul(a,b):
    x,y=a;u,w=b
    return sub(mul(x,u),mul(y,w)),plus(mul(x,w),mul(y,u))
def cadd(a,b):return plus(a[0],b[0]),plus(a[1],b[1])
def csub(a,b):return sub(a[0],b[0]),sub(a[1],b[1])
def conj(a):return a[0],neg(a[1])
def norm(a):return plus(sq(a[0]),sq(a[1]))
def complex_center(a):return complex(*((x+y)/(2*S) for x,y in a))
def plus_p(a,s):return mul(a[0],s),mul(a[1],s)
def sgn(x):return -1 if x[1]<0 else 1 if x[0]>0 else 0
one=(S,S)
def half_angle(k):
    q=v[((n+1)//2*k)%n]
    return (neg(q[0]),neg(q[1])) if k%2 else q
theta=[half_angle(k) for k in range(n+1)]
pr=[intmul(t[0],2) for t in theta[:lim+1]];rr=[intmul(t[1],2) for t in theta[:lim+1]]
pr2=[sq(t) for t in pr];rr2=[sq(t) for t in rr]
s2=div(sub(one,theta[3][0]),(2*S,2*S))
c=sqrt(sub(one,s2))
rc=[mul(t,c) for t in rr]
r_s2=[mul(t,s2) for t in rr2]
def first(lo,hi,pred):
    while lo<hi:
        mid=(lo+hi)//2
        if pred(mid):hi=mid
        else:lo=mid+1
    return lo
def data(i,j):
    return cadd(v[i],v[j]),norm(csub(v[i],v[j])),conj(csub(v[i],v[j]))
def discr(A,r,B,s):
    D=norm(csub(B,A))
    return D,sub(intmul(mul(r,s),4),sq(sub(plus(r,s),D)))
def intersect(A,r,B,s,D,disc):
    d=csub(B,A)
    m=cadd(A,plus_p(d,div(plus(sub(r,s),D),intmul(D,2))))
    side=plus_p((neg(d[1]),d[0]),sqrt(div(disc,intmul(sq(D),4))))
    return csub(m,side),cadd(m,side)
def power(z,B,r):return sub(norm(csub(z,B)),r)
def blocker(i,j,A,vec,B,s):
    # Floating angles only propose indices: all reported signs use interval arithmetic.
    ph=atan2(((complex_center(B)-complex_center(A))/complex_center(vec)).imag,
             ((complex_center(B)-complex_center(A))/complex_center(vec)).real)
    marks={}
    for sign,omit in ((-1,2*j%n),(1,2*i%n)):
        for addk in (0,1):
            mid=round((ph+int(sign<0)*pi+addk*pi)*n/tau)
            for off in (0,-1,1,-2,2,-3,3):
                k=(mid+off)%n
                if k==omit:continue
                q=cmul(vec,v[k]); z=cadd(A,q) if sign==1 else csub(A,q)
                pw=power(z,B,s); col=sgn(pw)
                if col:marks.setdefault(col,[sign,k,pw])
                if len(marks)==2:return [i,j,marks[-1],marks[1]]
    return None
def third(x,y,excluded):
    W=[complex_center(x),complex_center(y)]; vv=[complex_center(t) for t in v]
    for length in range(1,lim+1):
        c=abs(vv[0]+vv[length]);shift=pi*length/n
        guesses={0}
        for z in W:
            l=abs(z)
            if l==0 or c==0: continue
            u=(l*l+2*c*c-4)/(2*c*l)
            if not -1<=u<=1: continue
            ph=atan2(z.imag,z.real); ga=acos(u)
            for w in (ph-shift+ga,ph-shift-ga):
                k0=round(w*n/tau); guesses.update((k0+o)%n for o in range(-3,4))
        for i in sorted(guesses):
            j=(i+length)%n
            key=tuple(sorted((i,j)))
            if key in excluded:continue
            B,s,_=data(i,j)
            xp=power(x,B,s);yp=power(y,B,s)
            if sgn(xp)*sgn(yp)==-1:return [*key,xp,yp]
    return None

def dot(a,b):return plus(mul(a[0],b[0]),mul(a[1],b[1]))
def cross(a,b):return sub(mul(a[0],b[1]),mul(a[1],b[0]))
def strict_third_without_root(A,r,B,s,C,t):
    b=csub(B,A); c=csub(C,A); D=norm(b)
    J=sub(plus(D,r),s)
    K=sub(intmul(mul(D,r),4),sq(J))
    g=sub(mul(D,sub(plus(r,norm(c)),t)),mul(J,dot(b,c)))
    h=cross(b,c)
    return D[0]>0 and sub(sq(g),mul(K,sq(h)))[1]<0
replay=None
if a.verify_certificate:
    replay=json.loads(a.verify_certificate.read_bytes())
    assert [replay[k] for k in ('order','first_d','last_d','scale')]==[n,a.start,a.stop,S]
    assert len(replay['cuts'])==a.stop-a.start+1
    allcases=iter(replay['cases'])
    for d,row in enumerate(replay['cuts'],a.start):
        assert len(row)==lim-d+1

cuts=[];cases=[];count=0;identical=0
for d in range(a.start,a.stop+1):
    row=[]
    for e in range(d,lim+1):
        pe=plus(pr2[d],pr2[e]);p0=intmul(mul(pr[d],pr[e]),2)
        lb=sq(sub(rr[e],rr[d]));ub=sq(plus(rr[e],rr[d]))
        J=sqrt(sub(rr2[e],r_s2[d]))
        ml=sq(sub(J,rc[d]));mr=sq(plus(J,rc[d]))
        parity=(d+e)%2;m=(n-parity)//2+1;count+=m
        def distance(i):return sub(pe,mul(p0,theta[parity+2*i][0]))
        def interval(L,U):
            l=first(0,m,lambda i:distance(i)[1]>=L[0])
            h=first(l,m,lambda i:distance(i)[0]>U[1])
            # Monotonicity of the true distance extends these strict local bounds.
            assert l==0 or distance(l-1)[1]<L[0]
            assert h==m or distance(h)[0]>U[1]
            return l,h
        if replay:
            l0,h0,l1,h1=replay['cuts'][d-a.start][e-d]
            assert 0<=l0<=h0<=l1<=h1<=m
            assert l0==0 or distance(l0-1)[1]<lb[0]
            assert h1==m or distance(h1)[0]>ub[1]
            assert h0==l1 or (distance(h0)[0]>ml[1] and distance(l1-1)[1]<mr[0])
        else:
            l0,h0=interval(lb,ml);l1,h1=interval(mr,ub)
        assert 0<=l0<=h0<=l1<=h1<=m,(d,e,l0,h0,l1,h1)
        row.append([l0,h0,l1,h1])
        for i in (*range(l0,h0),*range(l1,h1)):
            if d==e and i==0:
                identical+=1;continue
            j=parity+2*i
            g=((j+d+2*n-e)//2)%n;b,c=sorted((g,(g+e)%n))
            assert (0,d)!=(b,c)
            A,ar,av=data(0,d); B,br,bv=data(b,c)
            D,dis=discr(A,ar,B,br)
            if replay:
                item=next(allcases)
                assert [item[k] for k in ('lengths','phase_slot','labels')]==[[d,e],i,[[0,d],[b,c]]]
                kind,w=item['class'],item['evidence']
                if kind=='no_cross':
                    assert dis[1]<0 and list(dis)==w
                elif kind=='blocker':
                    u,vv=w[:2]
                    if (u,vv)==(0,d):
                        center,vec,other,rs=A,av,B,br
                    else:
                        assert (u,vv)==(b,c)
                        center,vec,other,rs=B,bv,A,ar
                    for witness,sg in zip(w[2:],(-1,1),strict=True):
                        t,k,bound=witness
                        assert t in (-1,1) and 0<=k<n and k!=2*(u if t==1 else vv)%n
                        delta=cmul(vec,v[k])
                        z=cadd(center,delta) if t==1 else csub(center,delta)
                        prf=power(z,other,rs)
                        assert sgn(prf)==sg and list(prf)==bound
                elif kind=='third':
                    x,y=w[:2]
                    assert 0<=x<y<n and (x,y) not in ((0,d),(b,c))
                    AP,s,_=data(x,y)
                    assert strict_third_without_root(A,ar,B,br,AP,s)
                elif kind=='pending':
                    assert w is None and (d,b,c)==(22,214,1153)
                else:
                    raise ValueError(kind)
                cases.append(item)
                continue
            if dis[1]<0: tag='no_cross';w=dis
            elif dis[0]>0 and D[0]>0:
                w=blocker(0,d,A,av,B,br) or blocker(b,c,B,bv,A,ar)
                tag='blocker'
                if w is None:
                    x,y=intersect(A,ar,B,br,D,dis)
                    w=third(x,y,((0,d),(b,c)));tag='third' if w is not None else 'pending'
            else: tag='pending';w=None
            cases.append({'lengths':[d,e],'phase_slot':i,'labels':[[0,d],[b,c]],'class':tag,'evidence':w})
    cuts.append(row)
if replay:
    assert next(allcases,None) is None
    assert replay['normalized_slots']==count and replay['identical_labels_omitted']==identical
else:
    a.output.write_text(json.dumps({'order':n,'first_d':a.start,'last_d':a.stop,'scale':S,
    'normalized_slots':count,'identical_labels_omitted':identical,'cuts':cuts,'cases':cases},separators=(',',':'))+'\n')
tally={k:sum(w['class']==k for w in cases) for k in ('no_cross','blocker','third','pending')}
print(json.dumps({'normalized_slots':count,'tally':tally,'candidate_labels':[w['labels'] for w in cases if w['evidence'] is None],
    'sha256':hashlib.sha256((a.verify_certificate or a.output).read_bytes()).hexdigest(),'seed_replay':baseproof,'replayed_without_search':replay is not None},sort_keys=True))
