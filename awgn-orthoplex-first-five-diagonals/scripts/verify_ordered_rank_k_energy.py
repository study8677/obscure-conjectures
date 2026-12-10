#!/usr/bin/env python3
"""Exact ordered-pair mass, tensor cancellation, and tangent tests."""
from fractions import Fraction as Q
from random import Random

from verify_augmented_lift import dot, linear, project, solve_columns


def verify():
    rng = Random(150325)
    fixture_count = 0
    for r in range(2, 9):
        for discarded in range(3):
            dim = r + discarded
            eye = [[Q(int(i == j)) for j in range(dim)] for i in range(dim)]
            w = eye[:discarded]
            axes = eye[discarded:]
            anchor = [2*i for i in range(r)]
            tags = [i//2 for i in range(2*r)]
            reference = [x for a in axes for x in (a,[-y for y in a])]
            selected = [0,1] + [2*i+1 for i in range(1,r)]
            free = anchor[1:]
            pairs = [(i,j) for i in range(2*r) for j in range(2*r) if tags[i] != tags[j]]
            assert len(pairs)==4*r*(r-1) and len(set(pairs))==len(pairs)
            assert len({(i,j) for i,j in pairs if i<j})*2==len(pairs)
            g0 = [[(Q(int(tags[i]==j))-Q(1,r))/2 for j in range(r)] for i in range(2*r)]
            w0 = [-r*dot(g0[i],g0[j]) for i,j in pairs]
            assert sum(w0)==r*(r-1) and max(w0)==Q(1,4)
            for h in (2**12,2**15,2**18):
                raw = [[x+Q(rng.randint(-2,2),h) for x in a] for a in reference]
                y = [project(w,a) for a in raw]
                basis = [[Q(1)]+y[i][discarded:] for i in selected]
                fcols = [[Q(1)]+y[i][discarded:] for i in free]
                rows = [[Q(0)]*r for _ in y]
                for j in range(r):
                    f = [g0[i][j] for i in free]
                    rhs = [-a for a in linear(fcols,f)]
                    c = solve_columns(basis,rhs)
                    assert linear(basis,c)==rhs
                    for i,a in zip(selected+free,c+f,strict=True):
                        rows[i][j]=a
                    assert sum(g[j] for g in rows)==0
                    assert not any(linear(y,[g[j] for g in rows]))
                weight = [-r*dot(rows[i],rows[j]) for i,j in pairs]
                assert min(weight) > 0
                projected = [h*dot(y[i],y[j]) for i,j in pairs]
                original = [h*dot(raw[i],raw[j]) for i,j in pairs]
                # Grouped ordered cross mass equals r times summed squared tensor norms.
                tensors = [[sum(rows[i][a]*y[i][b] for i in range(2*k,2*k+2))
                            for a in range(r) for b in range(dim)] for k in range(r)]
                assert dot(weight,projected)==r*h*sum(dot(t,t) for t in tensors)
                assert dot(weight,projected)>=0
                eps = max((p-z for p,z in zip(projected,original,strict=True)),default=0)
                assert dot(weight,original) >= -max(eps,0)*sum(weight)
                # A synthetic admissible tangent majorant, not an approximation to exp.
                tangent = [max(0,1+z) for z in original]
                assert sum(weight)+dot(weight,original)<=max(weight)*sum(tangent)
                fixture_count += 1
    print(f"PASS {fixture_count} exact ordered-mass, tensor-cancellation, and tangent fixtures")


if __name__ == "__main__":
    verify()
