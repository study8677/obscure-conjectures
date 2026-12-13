#!/usr/bin/env python3
"""Finite rational checks for the inherited-scale and row-budget identities."""
from fractions import Fraction as Q
import json


def require(ok, why):
    if not ok:
        raise ValueError(why)


scale, residual, budgets = 0, 0, 0
for m in range(1,8):
    for seed in range(1,8):
        for t in [2,3,5,13,31,101,257,1009]:
            ell = [Q(1+(j+seed)%8,j+2) for j in range(m)]
            L = [Q((1+j+seed)*t**(1+(j+seed)%4),1+j) for j in range(m)]
            H = [l*(t+seed)**(1+j%3) for j,l in enumerate(L)]
            J = 1/sum(e/l for e,l in zip(ell,L))
            lam = [J*e/l for e,l in zip(ell,L)]
            for j in range(m):
                Hj = lam[j]*H[j]
                require(Hj>0 and J/Hj==L[j]/(ell[j]*H[j]), "inherited relative capacity")
                scale += 1
                Y = J*Q(seed-j,t)
                A = J*Q(j+2,1+seed)
                C = Q(1+seed,j+2)
                require(J <= C*A and Y/A == (Y/J)*(J/A), "residual comparable scale")
                require(abs(Y/A)<=C*abs(Y/J), "owner residual comparison")
                residual += 1
for n in range(1,9):
    for seed in range(41):
        w = [Q(1+(seed+7*j)%31,1+j) for j in range(n)]
        v = [z*Q(3+(seed+5*j)%10,6) for j,z in enumerate(w)]
        for i in range(n):
            D = [Q((seed+11*(j+1)*(i+1))%29,1+(j+i)%5) for j in range(n)]
            M = Q(1+(seed+i)%7,i+1)
            old = sum(z*x for z,x in zip(w,D))
            C = old/(w[i]*M*M)
            require(all(a<=2*b for a,b in zip(v,w)) and w[i]<=2*v[i], "retune input bounds")
            require(sum(z*x for z,x in zip(v,D))<=4*C*v[i]*M*M, "retuned row budget")
            budgets += 1
print(json.dumps({"inherited_capacity_identities":scale,"dominated_residual_checks":residual,
                  "retuned_nonnegative_row_budgets":budgets,
                  "range":"exact rational finite-time fixtures only; no divergence or spherical claim"},
                 sort_keys=True,indent=2))
