from itertools import product,combinations_with_replacement
from collections import Counter
def rk(A,lim):
    A=[a[:]for a in A];p=1;r=0
    for i in range(len(A)):
        d=A[i][i]
        if d<0:return False
        if not d:
            if any(A[j][i] for j in range(i+1,len(A))):return False
            continue
        r+=1
        if r>lim:return False
        for j in range(i+1,len(A)):
            for k in range(i+1,j+1):
                z,q=divmod(d*A[j][k]-A[j][i]*A[k][i],p)
                assert q==0
                A[j][k]=z
        p=d
    return True

def scan():
    J=25
    result={};summary=[]
    for m in range(3,7):
      for C in combinations_with_replacement(range(1,11),m):
        S=sum(c*(10-c)for c in C)
        if sum(C)!=23 or S>J+40:continue
        cols=[v for v in product(*(range(min(10-c,8//c)+1)for c in C))if sum(c*x for c,x in zip(C,v,strict=True))<=8]
        weights=[sum(c*x for c,x in zip(C,v,strict=True))for v in cols]
        yroom=[8-w for w in weights]
        traj=[];degrees=[];rows=[];dots=[];stats=Counter()
        def go(idx,tot,weight):
            stats['nodes']+=1
            n=len(traj)
            if n==5:
                if S-weight+sum(yroom[p]-d for p,d in zip(traj,degrees,strict=True))<=J:
                    return (traj[:],degrees[:],dots[:],tot)
                return None
            if S-weight-8*(5-n)>J:return None
            for j in range(idx,len(cols)):
                v=cols[j];w=weights[j]
                N=[a+b for a,b in zip(tot,v,strict=True)]
                if any(z>10-c for z,c in zip(N,C,strict=True)):continue
                if S-weight-w-8*(4-n)>J:continue
                if not n:
                    traj.append(j);degrees.append(0);dots.append(())
                    hit=go(j,N,w)
                    if hit:return hit
                    dots.pop();degrees.pop();traj.pop()
                    continue
                # Squared-distance upper bound, and the possible YY flags.
                Z=[tuple(a-b for a,b in zip(v,cols[t],strict=True))for t in traj]
                sq=[m*sum(x*x for x in z)-sum(z)**2 for z in Z]
                if any(q>36*m for q in sq):continue
                flags=[(0,1)if q<=34*m and d<yroom[t] else (0,)for t,d,q in zip(traj,degrees,sq,strict=True)]
                if m==6:flags=[tuple(b for b in f if q==(36-2*b)*m)for f,q in zip(flags,sq,strict=True)]
                z=Z[0];s0=sum(z)
                K=[m*sum(x*(a-b)for x,a,b in zip(z,cols[t],cols[traj[0]],strict=True))-s0*sum(a-b for a,b in zip(cols[t],cols[traj[0]],strict=True))for t in traj[1:]]
                for bits in product(*flags):
                    if sum(bits)>yroom[j]:continue
                    diag=m*(36-2*bits[0])-sq[0]
                    row=[m*(18+bits[i]-bits[0]-dots[i][0])-K[i-1]for i in range(1,n)]+[diag]
                    stats['ranks']+=1
                    if not rk([*rows,row],6-m):continue
                    rows.append(row)
                    for a,b in enumerate(bits):degrees[a]+=b
                    degrees.append(sum(bits));traj.append(j);dots.append(bits)
                    hit=go(j,N,weight+w)
                    if hit:return hit
                    dots.pop();traj.pop();degrees.pop()
                    for a,b in enumerate(bits):degrees[a]-=b
                    rows.pop()
            return None
        out=go(0,[0]*m,0)
        summary.append((C,len(cols),dict(stats),bool(out)))
        if out:
            result[C]=([cols[j]for j in out[0]],out[1:])
            print('witness',C,result[C],flush=True)
    print('result',len(result),sum(r[2].get('nodes',0)for r in summary),sum(r[2].get('ranks',0)for r in summary),len(summary),flush=True)
    return result,summary
if __name__=='__main__':scan()
