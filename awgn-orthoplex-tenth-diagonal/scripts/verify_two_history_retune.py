"""Finite exact replays of paired retuning with calibration history on both sides.

The fixtures solve the ordinary-coordinate cancellation system and check
positive comparable weights and unit mass. It is an algebra fixture, not
a proof of compact limits or of the remaining disjoint-activation branch.
"""
from fractions import Fraction as F
from itertools import product
from verify_last_secondary_triple import add, mul, solve
import json


def results():
    checks=0
    for a,b,c,k in product(range(-3,4),range(-3,4),range(1,5),(16,64,256,1024)):
        EA1=(F(1),F(a,k),F(0),F(0),F(0))
        EA2=(F(0),F(1),F(b,k),F(0),F(0))
        EB1=(F(0),F(0),F(1),F(a,k),F(0))
        EB2=(F(0),F(0),F(0),F(1),F(b,k))
        Y=(F(b,k),F(0),F(a,k),F(0),F(1))
        X=(F(a,k),F(-b,k),F(b,k),F(-a,k),F(-c))
        u,w=F(k),F(k*k)
        d1,d2,e1,e2,z=solve((EA1,EA2,EB1,EB2,Y),mul(-1,X))
        assert z>0 and add(X,mul(d1,EA1),mul(d2,EA2),mul(e1,EB1),mul(e2,EB2),mul(z,Y))==(0,0,0,0,0)
        mu=z*u/w
        A=(F(1,3)+d1/w,F(1,3)+d2/w,F(1,3))
        B=(mu*(F(1,3)+e1/(z*u)),mu*(F(1,3)+e2/(z*u)),mu/3)
        assert all(F(1,6)<=a<=F(2,3) for a in A)
        assert all(mu/6<=b<=2*mu/3 for b in B)
        assert (B[0]-mu/3)*w==e1 and (B[1]-mu/3)*w==e2
        assert sum(x/sum(A+B) for x in A+B)==1
        checks+=1
    return {"exact_double_history_balances":checks}


if __name__=="__main__":
    print(json.dumps(results(),sort_keys=True))
