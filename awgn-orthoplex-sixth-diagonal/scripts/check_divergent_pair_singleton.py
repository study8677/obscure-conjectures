"""Exact finite regression for the one-divergent-pair and singleton assembly.

These constructed rational data check weight mass, full projection, and
cross-score identities; they do not verify the full sixth diagonal.
"""
from fractions import Fraction as F
import hashlib
import random

from verify_merged_as_owner_exterior import proj, plus
from verify_merged_owner_frame_charge import dot
from verify_retuned_physical_companion import scale


def main():
    rng = random.Random(648161)
    digest = hashlib.sha256()
    for t in range(750):
        n = rng.randrange(2, 6)
        eps = F(1, t+40)
        W = [[F(i==j) for j in range(n)]+[eps*rng.randrange(-9,10) for _ in range(3)] for i in range(n)]
        H = []
        for j in range(3):
            _, x = proj(W,[F(0)]*n+[F(k==j) for k in range(3)])
            for b in H:
                x = plus(x,scale(-dot(x,b)/dot(b,b),b))
            H.append(x)
        a, z, e = H
        u, v, w = (F(1, 10**rng.randrange(1, 40)) for _ in range(3))
        α0, α1 = u/(u+v), v/(u+v)
        z0 = F(1,t+3)
        raw0 = plus(scale(1/u,a),plus(scale(-1/w,z),scale(eps,e)))
        raw1 = plus(scale(-1/v,a),plus(scale(-1/w,z),scale(eps,e)))
        a0, a1 = plus(raw0,scale(eps,W[0])), plus(raw1,scale(-eps,W[0]))
        singleton = plus(scale(1/z0,z),scale(eps,W[-1]))
        rho = z0/w
        l, m = 1/(1+rho),rho/(1+rho)
        theta = [l*α0,l*α1]
        assert sum(theta)+m==1 and w*(m/l)/z0==1
        M = plus(plus(scale(theta[0],a0),scale(theta[1],a1)),scale(m,singleton))
        _, P = proj(W,M)
        assert P == scale(l*eps,e)
        pre = plus(scale(α0,a0),scale(α1,a1))
        K = F(4)
        D = K-dot(pre,singleton)
        assert w*z0*D == w*z0*K+dot(z,z)-w*z0*eps*dot(pre,W[-1])
        # Two companion sites on the remaining ray, plus a tiny
        # perpendicular remainder. Reweight exactly, with no mass loss.
        b0 = plus(scale(1/u,e),scale(eps,a))
        b1 = plus(scale(-1/v+eps,e),scale(-eps,a))
        correction = -(α0*dot(e,b0)+α1*dot(e,b1))/(dot(e,b0)-dot(e,b1))
        beta = [α0+correction,α1-correction]
        V = plus(scale(beta[0],b0),scale(beta[1],b1))
        assert sum(beta)==1 and min(beta)>0
        assert dot(e,V)==dot(P,V)==0
        assert dot(P,scale(u,b0))==l*eps*dot(e,e)
        digest.update(repr((theta,m,D,P,beta,dot(P,V))).encode())
    print(f"750 exact one-divergent merge fixtures: {digest.hexdigest()}")


if __name__ == '__main__':
    main()
