#!/usr/bin/env python3
"""Exact finite replay of indexed singular-rank splits and branch witnesses."""
from fractions import Fraction as Q
from random import Random
from verify_finite_lemmas import inv
from verify_augmented_lift import dot, linear, project


def run():
    rng = Random(10330)
    checked = [0, 0]
    for codim in (0, 1):
        for r in range(3, 8):
            for trial in range(12):
                sizes = [rng.randint(2, 4) for _ in range(r)]
                regular = trial % 3
                n = regular + sum(s - 1 for s in sizes) + codim
                eye = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
                groups, v = [], eye[:regular]
                at = regular
                for s in sizes:
                    tail = eye[at:at+s-1]
                    anchor = [-sum(c) for c in zip(*tail, strict=True)]
                    groups.append(list(range(len(v), len(v)+s)))
                    v.extend([anchor] + tail)
                    at += s-1
                perm = list(range(len(v)))
                rng.shuffle(perm)
                old_to_new = {i:j for j,i in enumerate(perm)}
                v = [v[i] for i in perm]
                regular_ids = [old_to_new[i] for i in range(regular)]
                groups = [[old_to_new[i] for i in group] for group in groups]
                tails = [i for g in groups for i in g[1:]]
                anchors = [g[0] for g in groups]
                assert sorted(regular_ids + tails + anchors) == list(range(len(v)))
                assert all(not any(linear([v[i] for i in group], [Q(1,len(group))]*len(group)))
                           for group in groups)
                scale = Q(1, 2048)
                x = [[p+scale*rng.randint(-3,3) for p in row] for row in v]
                w = [x[i] for i in regular_ids]
                y = [project(w,row) for row in x]
                if codim == 0:
                    tag = {i:(a,Q(1,len(group))) for a,group in enumerate(groups) for i in group}
                    def simplex_at(i):
                        a,w = tag[i]
                        return [(Q(int(a==j))-Q(1,r))*w for j in range(r)]
                    for i,(a,w) in tag.items():
                        for j,(b,z) in tag.items():
                            if a!=b:
                                assert -dot(simplex_at(i),simplex_at(j)) == w*z/r
                    selected = groups[0] + [i for g in groups[1:] for i in g[1:]]
                    free = anchors[1:]
                    assert len(selected)+regular == n+1
                    assert sorted(selected+free) == sorted(anchors+tails)
                    from verify_augmented_lift import solve_columns
                    for j in range(r):
                        c0 = {i:(Q(int(a==j))-Q(1,r))/len(group)
                              for a,group in enumerate(groups) for i in group}
                        assert sum(c0.values()) == 0
                        assert not any(linear([v[i] for i in c0],list(c0.values())))
                        b = [[Q(1)]+y[i] for i in selected]
                        target = [-z for z in linear([[Q(1)]+y[i] for i in free],
                                                     [c0[i] for i in free])]
                        g = solve_columns(b,target)
                        assert linear(b,g) == target
                else:
                    diffs = [[a-b for a,b in zip(y[i],y[g[0]],strict=True)]
                             for g in groups for i in g[1:]]
                    j = w+diffs
                    assert len(j) == n-1
                    z = [dot(row,[-v[-1] for v in j]) for row in inv([v[:-1] for v in j])] + [Q(1)]
                    assert all(dot(row,z) == 0 for row in j) and dot(z,z)>0
                checked[codim] += 1
    print(f"PASS {checked[0]} exact indexed affine-branch fixtures, "
          f"{checked[1]} exact indexed moving-normal fixtures")


if __name__ == '__main__':
    run()
