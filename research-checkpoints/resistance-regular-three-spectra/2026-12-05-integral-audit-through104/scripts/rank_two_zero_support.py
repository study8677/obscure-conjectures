"""One-class rank-two Gram moment exclusions."""
from math import isqrt,gcd
import ast,json,sys
def screen(n,d,e,roots,ms,H):
    for j,rank in zip(roots,ms):
        if rank!=2:continue
        x,y=[r for r in roots if r!=j]
        den=(j-x)*(j-y);sgn=1 if den>0 else -1
        P=x*y;g=gcd(P,n);F=n//g
        a,b=[sgn*(F*(v*v+v-(x+y)*v+P)-P//g) for v in (d,e)]
        S=F*abs(den)
        if min(a,b)!=0 or max(a,b)<1:continue
        q=max(a,b);cnt=(n-H) if a else H
        cert=[]
        for p in range(1-q,q):
            det=q*q-p*p
            u=det
            while (g0:=gcd(u,S))>1:u//=g0
            if isqrt(u)**2!=u:
                cert.append([p,'SQUARECLASS',det,u]);continue
            points=[(s,t) for s in range(-q,q+1) for t in range(-q,q+1)
                    if q*s*s-2*p*s*t+q*t*t==q*det]
            assert points
            for v,w in [(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1)]:
                moment=S*((v*v+w*w)*q+2*v*w*p)
                values=sorted({(v*s+w*t)**2 for s,t in points})
                low,high=values[0],values[-1]
                m=moment-(v*q+w*p)**2-(v*p+w*q)**2
                m-=(cnt-2)*low
                if not 0<=m<=(cnt-2)*(high-low):
                    cert.append([p,'BOUNDS',v,w,low,high,m]);break
                gD=gcd(*(x-low for x in values))
                if gD and m%gD:
                    cert.append([p,'CONGRUENCE',v,w,low,gD,m]);break
            else:
                break
        else:
            return [j,q,S,cnt,cert]
    return None
if __name__=='__main__':
    for line in open(sys.argv[1]):
        row,status,_=json.loads(line)
        if status!='RETAIN':continue
        z=screen(*row)
        print(json.dumps([row,'CLOSED' if z else 'RETAIN',z],separators=(',',':')))
