from fractions import Fraction as F
from math import gcd

N = 320
ROWS = (
    (38, 4, 32, 40, 72),
    (46, 4, 40, 48, 60),
    (50, 8, 40, 52, 84),
    (58, 4, 52, 60, 108),
)

def cases(h, a, b, c, H):
    offset = F(b*c, N)
    def project_diag(d):
        return d*d+d-(b+c)*d+b*c-offset
    ph, pl = project_diag(h), project_diag(h-1)
    # Largest possible integer shifted pairing, calculated without a square root.
    common_upper = max(v for v in range(N+1)
                       if (v-offset)**2 <= ph*pl)
    mixed_pair_upper = common_upper-offset
    mixed_cost = ph-mixed_pair_upper
    mixed_codegree_cap = common_upper + (2*h-1)-(b+c)
    triangle_intercept = (h**3+3*h*h - (a+b+c)*(h*h+h)
                          + (a*b+a*c+b*c)*h-a*b*c+F(a*b*c,N))
    assert triangle_intercept.denominator == 1
    print(f'row {h-1}/{h} roots {a},{b},{c}: mixed cost {mixed_cost}; '
          f'mixed codegree cap {mixed_codegree_cap}; triangle intercept {triangle_intercept}')
    shift = b+c-2*h-offset
    passing, failed = [], []
    for A in range(1, H+1):
        for B in range(A, H//A+1):
            k = c-A-B
            if not 0 <= k <= h or k > a*ph/mixed_cost:
                continue
            if (triangle_intercept-k) % 2:
                continue
            avail = a*ph-k*mixed_cost
            local_center=F(A*B,A+B)
            free_center=F(N,c)-local_center
            if free_center<0:
                failed.append((A,B,'projected center',local_center,F(N,c)))
                continue
            def allowed(size, opposite):
                q=F(size)-F(size*size,A+B)
                residual=1-F(opposite*size,A+B)
                return q<=3 and ((not residual) if free_center==0 else
                                  q+residual*residual/free_center<=3)

            best = None
            for full_on_A in (True, False):
                # A projection that hits every edge has two mask descriptions.
                # Assign all such lows to the designated side.
                ra = max((i for i in range(A+int(full_on_A)) if allowed(i,B)),default=0)
                rb = max((i for i in range(B+int(not full_on_A)) if allowed(i,A)),default=0)
                deficits = []
                for r in range(k+1):
                    s = k-r
                    if (r and ra == 0) or (s and rb == 0):
                        continue
                    wa = ((A-1)*(ph-(A-2+k+shift))+(A-ra)*r)
                    wb = ((B-1)*(ph-(B-2+k+shift))+(B-rb)*s)
                    deficits.append(max(0,wa)+max(0,wb))
                if not deficits:
                    best = ('no populations', 'none')
                    break
                D = min(deficits)
                if D > avail and (best is None or D > best[0]):
                    best = (D, 'A' if full_on_A else 'B')
            if best is None:
                passing.append((A,B))
            else:
                D, side = best
                failed.append((A, B, f'deficit (full assigned {side})', D, avail))
    for A,B,why,left,right in failed:
        print(f'  K{A},{B} excluded: {why} {left} vs {right}')
    forced = [(A,B) for A,B,*_ in failed if A*B+A*B//gcd(A,B)>H]
    print(f'  excluded {len(failed)}; survivors {len(passing)}')
    print(f'  pure degree pairs excluded even without completeness hypothesis: {forced}')
    assert all(A <= 3 for A,B in passing)
    print(f'  necessary possibilities: {passing}')
    return {(A,B) for A,B,*_ in failed}

found = [cases(*row) for row in ROWS]
assert {(4,14),(4,16),(4,18),(5,9),(5,11)} <= found[0]
assert (5,11) in found[2]
assert {(4,13),(4,15),(4,17),(4,19),(4,21),(4,23),(4,25),(4,27)} <= found[3]

assert [len(t) for t in found]==[18,14,18,42]
