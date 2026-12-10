"""Finite exact regression of retuned companion score identities.
Not a proof of the sixth diagonal or a verification of all geometric hypotheses.
"""
from fractions import Fraction as F
import hashlib
import random

from verify_merged_owner_frame_charge import dot
from verify_merged_as_owner_exterior import proj, plus


def scale(a,x):
    return [a*u for u in x]


def main():
    rng = random.Random(648151)
    digest = hashlib.sha256()
    for t in range(850):
        n = rng.randrange(3, 6)
        eps = F(1, 35+t)
        W = [[F(i==j) for j in range(n)]+[eps*rng.randrange(-12, 13) for _ in range(3)]
             for i in range(n)]
        g = [F(0)]*n+[F(1),F(0),F(0)]
        _, E = proj(W,g)
        h = [F(0)]*n+[F(0),F(1),F(0)]
        _, T = proj(W,h)
        T = plus(T,scale(-dot(T,E)/dot(E,E),E))
        u, v = (F(1,10**rng.randrange(1,32)) for _ in range(2))
        w = [u/(u+v),v/(u+v)]
        B0 = plus(scale(1/u,E),scale(eps,T))
        B1 = plus(scale(-1/v,E),scale(eps,T))
        # Tiny but nonzero exposure along the selected ray.
        B1 = plus(B1,scale(eps,E))
        base = plus(scale(w[0],B0),scale(w[1],B1))
        delta = -dot(E,base)/(dot(E,B0)-dot(E,B1))
        beta = [w[0]+delta,w[1]-delta]
        assert all(a/2<=b<=2*a for a,b in zip(w,beta)) and sum(beta)==1
        V = plus(scale(beta[0],B0),scale(beta[1],B1))
        assert dot(E,V)==0
        _, Q = proj(W[-2:],V)
        cq, FQ = proj(W,Q)
        assert dot(E,Q)==dot(E,FQ)==0
        _, tail = proj(W[:-2],W[-1])
        amp = F(rng.randrange(-1000,1001),t+1)
        P = plus(scale(amp,E),tail)
        _, PP = proj(W,P)
        assert PP==scale(amp,E)
        assert all(dot(P,r)==0 for r in W[:-2])
        assert dot(P,Q) == sum(dot(P,r)*c for r,c in zip(W,cq))
        M = plus(P,scale(F(2,5),W[0]))
        raw = [dot(M,B0),dot(M,B1)]
        K = max([F(0)]+raw)+1
        D = K-dot(M,V)
        assert D == sum(b*(K-x) for b,x in zip(beta,raw))
        assert all(b*(K-x)<=D for b,x in zip(beta,raw))
        assert dot(PP,scale(u,B0)) == amp*dot(E,E)
        digest.update(repr((beta,amp,D,dot(P,Q),dot(PP,E))).encode())
    print(f"850 exact retuned companion score fixtures: {digest.hexdigest()}")


if __name__ == '__main__':
    main()
