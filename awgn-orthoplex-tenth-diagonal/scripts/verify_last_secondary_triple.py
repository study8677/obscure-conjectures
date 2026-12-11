"""Finite exact coefficient replay for a historical pair plus a fresh pair and guard.

Independent of Lean and the signed virtual probes: this directly solves the
five-coordinate constraint system for two old corrections, the fresh pair
mass, its antisymmetric perturbation, and the guard mass. This is only a
model-level replay of algebra, not diagonal closure or an asymptotic test.
"""
from fractions import Fraction as F
from itertools import product
import json


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def mul(a, x):
    return tuple(a * b for b in x)


def solve(columns, rhs):
    mat = [list(row) for row in zip(*columns, rhs)]
    for j in range(len(rhs)):
        k = next(i for i in range(j, len(rhs)) if mat[i][j])
        mat[j], mat[k] = mat[k], mat[j]
        mat[j] = [v / mat[j][j] for v in mat[j]]
        for i, row in enumerate(mat):
            if i != j:
                mat[i] = [v - row[j] * u for v, u in zip(row, mat[j])]
    return [row[-1] for row in mat]


def results():
    checks = 0
    for a,b,k,h in product(range(1,6),range(1,6),(32,128,512,2048),(-2,-1,0,1,2)):
        x = (F(h,k), F(2*h,k), F(-a), F(-b), F(h,k))
        prior1 = (F(1), F(h,k), F(0), F(0), F(0))
        prior2 = (F(h,k), F(1), F(0), F(0), F(0))
        q = (F(0), F(0), F(2), F(-1), F(h,k))
        z = (F(0), F(0), F(0), F(0), F(1))
        e = (F(0), F(0), F(-1), F(2), F(0))
        d1,d2,c,t,r = solve((prior1,prior2,q,z,e),mul(-1,x))
        assert add(x,mul(d1,prior1),mul(d2,prior2),mul(c,q),mul(t,z),mul(r,e)) == (0,0,0,0,0)
        assert c > 0 and r > 0
        # q is the symmetric center of the fresh pair. A fast-decaying
        # tail scale turns the solved antisymmetric part into a weight shift.
        I=F(1,k*k)
        mu1,mu2 = c/2+t*I,c/2-t*I
        assert c/4 <= mu1 <= c and c/4 <= mu2 <= c
        p1,p2=add(q,mul(1/(2*I),z)),add(q,mul(-1/(2*I),z))
        assert add(mul(mu1,p1),mul(mu2,p2)) == add(mul(c,q),mul(t,z))
        old1,old2,old3=F(1,3)+d1/k,F(1,3)+d2/k,F(1,3)
        assert min(old1,old2,old3) > 0
        pack=old1,old2,old3,mu1,mu2,r
        assert sum(v/sum(pack) for v in pack)==1
        checks+=1
    return {"exact_five_probe_balance_checks":checks}


if __name__ == "__main__":
    print(json.dumps(results(),sort_keys=True))
