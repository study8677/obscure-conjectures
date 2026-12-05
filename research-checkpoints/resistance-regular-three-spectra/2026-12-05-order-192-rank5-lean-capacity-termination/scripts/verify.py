from itertools import product

points = tuple(product(range(3), repeat=2))
choices = [tuple(product(range(x+1), range(y+1))) for x,y in points]
tables = cases = tight = 0
for targets in product(*choices):
    descent = dict(zip(points, targets, strict=True))
    tables += 1
    for initial in points:
        cases += 1
        bound = sum(initial)
        cur = initial
        for moves in range(bound + 1):
            nex = descent[cur]
            if nex == cur:
                tight += moves == bound
                break
            assert sum(nex) < sum(cur)
            cur = nex
        else:
            raise AssertionError((initial, descent))
assert (tables, cases) == (46656, 419904)
def step(point):
    x, y = point
    return (x-1, y) if x else (0, max(0,y-1))
p = (2,2)
for _ in range(4):
    q = step(p)
    assert q != p
    p = q
assert p == (0,0) == step(p)
print(f"{tables} exhaustive descent maps, {cases} initial states, {tight} tight instances")
