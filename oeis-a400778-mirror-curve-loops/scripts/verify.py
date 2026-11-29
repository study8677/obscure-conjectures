#!/usr/bin/env python3
"""Independent exact-integer verification for OEIS A400778 (Mirror Curve Single-Loop Counts).

Verifies:
1. Brute-force geometric single-loop mirror curve counts T(m, n) on 14 small grids.
2. All four determinant reduction links:
   - Link 1 (BEST): T(m, n) = det L_out(wallDigraph(m, n))
   - Link 2 (Rooted scaled Sylvester): det L_out(wallDigraph) = 2^((m-1)(n-1)) * det L_out(gridDigraph)
   - Link 3 (Bipartite Schur complement): det L_out(wallDigraph) = 4^|E_int| * det L(G_even^full)
   - Link 4 (Planar Duality / Master Theorem): T(m, n) = 4^|E_int| * det L_O(m, n)
3. Exact closed forms (including row m = 5 in Z[alpha]/(alpha^2 - 3*alpha + 1)) and all six OEIS A400778 conjectures (plus symmetry T(m, n) = T(n, m)).
4. All 47 official OEIS A400778 inline `data` terms (antidiagonal order through T(2, 9)).
"""

from __future__ import annotations
import sys


def exact_det(mat: list[list[int]]) -> int:
    """Fraction-free Bareiss algorithm for exact integer determinant."""
    n = len(mat)
    if n == 0:
        return 1
    A = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_row = None
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap_row = r
                    break
            if swap_row is None:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * pivot - A[i][k] * A[k][j]
                assert num % prev_pivot == 0
                A[i][j] = num // prev_pivot
        prev_pivot = pivot
    return sign * A[n - 1][n - 1]


def brute_force_T(m: int, n: int) -> int:
    """Directly enumerate all 2^W mirror placements on an m x n dot grid and count single loops.

    Matches A400778/MirrorCurve.lean exactly:
    - 4*m*n half-edges (r, c, d) with d in {0:N, 1:E, 2:S, 3:W}
    - Checkerboard twist sgn(r, c) = (r + c) % 2:
      even (r+c)%2==0 rotates CW (0->1->2->3->0), odd rotates CCW (0->3->2->1->0)
    - Boundary walls always reflect (keep cell, flip direction d -> (d+2)%4? No: stay at wall -> bounce back:
      specifically each internal edge between adjacent cells either has NO mirror (cross to neighbor, same entry
      flipped direction) or HAS a mirror (reflect back into same cell, flipped direction)).
    - Single loop iff the permutation on 4*m*n darts has exactly 1 cycle.
    """
    # Internal walls:
    # Horizontal walls between (r, c) S-port and (r+1, c) N-port: 0 <= r < m-1, 0 <= c < n
    # Vertical walls between (r, c) E-port and (r, c+1) W-port: 0 <= r < m, 0 <= c < n-1
    h_walls = [(r, c) for r in range(m - 1) for c in range(n)]
    v_walls = [(r, c) for r in range(m) for c in range(n - 1)]
    num_h = len(h_walls)
    num_walls = num_h + len(v_walls)
    total_darts = 4 * m * n

    def dart_id(r: int, c: int, d: int) -> int:
        return ((r * n + c) << 2) | d

    # Precompute inside-cell deflection sigma (depends only on checkerboard parity)
    sigma = [0] * total_darts
    for r in range(m):
        for c in range(n):
            cw = (r + c) % 2 == 0
            for d in range(4):
                nd = (d + 1) % 4 if cw else (d + 3) % 4
                sigma[dart_id(r, c, d)] = dart_id(r, c, nd)

    # Precompute base involution (all mirrors present = every port reflects to itself)
    # Wait: a dart is an oriented half-edge arriving at a wall midpoint from cell (r,c) in direction d.
    # At an internal wall between u=(r,c,S) and v=(r+1,c,N):
    # - mirror present (bit=1): u bounces back into (r,c) from S, so next dart is sigma(r,c,S);
    #   actually in MirrorCurve.lean, the transition is:
    #   exit cell (r,c) via direction d -> if mirror (or boundary), re-enter (r,c) at direction d;
    #   if no mirror, enter neighbor cell at opposite direction (d+2)%4.
    #   Then inside the cell, turn to sigma(cell, entry_dir).
    # Let's build the base transition table for all-mirrors vs no-mirror per wall!
    # For dart (r,c,d) = exiting (r,c) in direction d:
    #   with mirror at its wall: next exit dart is sigma[r, c, d]
    #   without mirror at its wall: enter neighbor (r',c') from (d+2)%4, next exit dart is sigma[r', c', (d+2)%4].
    mirror_next = sigma[:]
    open_next = sigma[:]
    wall_of_dart = [-1] * total_darts

    for idx, (r, c) in enumerate(h_walls):
        d1 = dart_id(r, c, 2)      # S of (r, c)
        d2 = dart_id(r + 1, c, 0)  # N of (r+1, c)
        wall_of_dart[d1] = idx
        wall_of_dart[d2] = idx
        open_next[d1] = sigma[d2]
        open_next[d2] = sigma[d1]

    for j, (r, c) in enumerate(v_walls):
        idx = num_h + j
        d1 = dart_id(r, c, 1)      # E of (r, c)
        d2 = dart_id(r, c + 1, 3)  # W of (r, c+1)
        wall_of_dart[d1] = idx
        wall_of_dart[d2] = idx
        open_next[d1] = sigma[d2]
        open_next[d2] = sigma[d1]

    count = 0
    for mask in range(1 << num_walls):
        # Follow cycle starting from dart 0 and check if cycle length == total_darts
        cur = 0
        steps = 0
        while True:
            w = wall_of_dart[cur]
            if w == -1 or ((mask >> w) & 1):
                cur = mirror_next[cur]
            else:
                cur = open_next[cur]
            steps += 1
            if cur == 0:
                break
        if steps == total_darts:
            count += 1
    return count


def det_wall_digraph(m: int, n: int) -> int:
    """Link 1: det L_out(wallDigraph(m, n)) with root = last wall vertex."""
    # Vertices: walls = horizontal edges (m+1)*n + vertical edges m*(n+1)
    # Wait: in MirrorCurve.lean, wallDigraph vertices are all 2*m*n + m + n grid edges;
    # boundary edges have out-degree 1, internal edges have out-degree 2.
    # Let's index H-edges (R, c) for 0<=R<=m, 0<=c<n and V-edges (r, C) for 0<=r<m, 0<=C<=n.
    # Each cell (r, c) with parity p=(r+c)%2 induces a 4-cycle on its 4 boundary edges:
    #   even: N(r,c) -> E(r,c+1) -> S(r+1,c) -> W(r,c) -> N(r,c)
    #   odd:  N(r,c) -> W(r,c) -> S(r+1,c) -> E(r,c+1) -> N(r,c)
    num_h = (m + 1) * n
    num_v = m * (n + 1)
    N = num_h + num_v

    def h_id(R: int, c: int) -> int:
        return R * n + c

    def v_id(r: int, C: int) -> int:
        return num_h + r * (n + 1) + C

    adj = [[0] * N for _ in range(N)]
    for r in range(m):
        for c in range(n):
            uN = h_id(r, c)
            uE = v_id(r, c + 1)
            uS = h_id(r + 1, c)
            uW = v_id(r, c)
            if (r + c) % 2 == 0:
                cyc = [(uN, uE), (uE, uS), (uS, uW), (uW, uN)]
            else:
                cyc = [(uN, uW), (uW, uS), (uS, uE), (uE, uN)]
            for u, v in cyc:
                adj[u][v] += 1

    # Reduced out-Laplacian deleting last vertex (N - 1)
    K = N - 1
    L = [[0] * K for _ in range(K)]
    for i in range(K):
        L[i][i] = sum(adj[i])
        for j in range(K):
            if i != j:
                L[i][j] = -adj[i][j]
    return exact_det(L)


def det_grid_digraph(m: int, n: int) -> int:
    """Link 2: det L_out(K_{m,n}) on grid corners (R, C), rooted at (0, 0).

    Even corners (R+C even) send horizontal arcs to (R, C+-1);
    odd corners (R+C odd) send vertical arcs to (R+-1, C).
    Equivalently, each even cell orients its 4 edges CW and each odd cell CCW,
    giving a simple digraph whose line digraph is wallDigraph(m, n).
    """
    verts = [(R, C) for R in range(m + 1) for C in range(n + 1) if (R, C) != (0, 0)]
    idx = {v: i for i, v in enumerate(verts)}
    K = len(verts)
    adj = [[0] * (K + 1) for _ in range(K + 1)]
    root = K

    def vid(R: int, C: int) -> int:
        return root if (R, C) == (0, 0) else idx[(R, C)]

    edges = set()
    for r in range(m):
        for c in range(n):
            if (r + c) % 2 == 0:
                cyc = [((r, c), (r, c + 1)), ((r, c + 1), (r + 1, c + 1)),
                       ((r + 1, c + 1), (r + 1, c)), ((r + 1, c), (r, c))]
            else:
                cyc = [((r, c), (r + 1, c)), ((r + 1, c), (r + 1, c + 1)),
                       ((r + 1, c + 1), (r, c + 1)), ((r, c + 1), (r, c))]
            for u, v in cyc:
                edges.add((u, v))

    for u, v in edges:
        adj[vid(*u)][vid(*v)] = 1

    L = [[0] * K for _ in range(K)]
    for i in range(K):
        L[i][i] = sum(adj[i])
        for j in range(K):
            if i != j:
                L[i][j] = -adj[i][j]
    return exact_det(L)


def det_even_full(m: int, n: int) -> int:
    """Link 3: det L(G_even^full(m, n)) on all non-root even-parity corners (R+C)%2==0."""
    verts = [(R, C) for R in range(m + 1) for C in range(n + 1)
             if (R + C) % 2 == 0 and (R, C) != (0, 0)]
    K = len(verts)
    L = [[0] * K for _ in range(K)]
    for i, (ri, ci) in enumerate(verts):
        # Diagonal entry = number of grid cells incident to (ri, ci)
        r_deg = 2 if (0 < ri < m) else 1
        c_deg = 2 if (0 < ci < n) else 1
        L[i][i] = r_deg * c_deg
        for j, (rj, cj) in enumerate(verts):
            if i != j and abs(ri - rj) == 1 and abs(ci - cj) == 1:
                L[i][j] = -1
    return exact_det(L)


def odd_int_laplacian(m: int, n: int) -> list[list[int]]:
    """Link 4: Odd-interior grounded Laplacian L_O(m, n)."""
    verts = [(R, C) for R in range(1, m) for C in range(1, n) if (R + C) % 2 == 1]
    K = len(verts)
    L = [[0] * K for _ in range(K)]
    for i, (ri, ci) in enumerate(verts):
        L[i][i] = 4
        for j, (rj, cj) in enumerate(verts):
            if i != j and abs(ri - rj) == 1 and abs(ci - cj) == 1:
                L[i][j] = -1
    return L


def T_master(m: int, n: int) -> int:
    """Master Theorem: T(m, n) = 4^(((m-1)(n-1)+1)//2) * det L_O(m, n)."""
    e_int = ((m - 1) * (n - 1) + 1) // 2
    return (4 ** e_int) * exact_det(odd_int_laplacian(m, n))


def tridiag_seq(d: int, p: int, k: int) -> int:
    g0, g1 = 0, 1
    if k == 0:
        return g0
    if k == 1:
        return g1
    for _ in range(2, k + 1):
        g0, g1 = g1, d * g1 - p * g0
    return g1


class R5:
    """Exact arithmetic in Z[alpha] / (alpha^2 - 3*alpha + 1)."""
    def __init__(self, a: int, b: int = 0):
        self.a = a
        self.b = b

    def __add__(self, o: R5) -> R5:
        return R5(self.a + o.a, self.b + o.b)

    def __sub__(self, o: R5) -> R5:
        return R5(self.a - o.a, self.b - o.b)

    def __neg__(self) -> R5:
        return R5(-self.a, -self.b)

    def __mul__(self, o: R5) -> R5:
        return R5(self.a * o.a - self.b * o.b,
                  self.a * o.b + self.b * o.a + 3 * self.b * o.b)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, R5) and self.a == o.a and self.b == o.b


def tridiag_seq_R5(d: R5, p: R5, k: int) -> R5:
    g0, g1 = R5(0), R5(1)
    if k == 0:
        return g0
    if k == 1:
        return g1
    for _ in range(2, k + 1):
        g0, g1 = g1, d * g1 - p * g0
    return g1


def main() -> int:
    print("=== OEIS A400778 Exact-Integer Verification ===\n")

    # 1. Brute-force vs Link 1, Link 2, Link 3, Link 4 on small grids
    small_grids = [
        (1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (2, 4),
        (3, 1), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3),
    ]
    print("[1/5] Brute-force geometric enumeration vs Links 1-4:")
    for m, n in small_grids:
        t_bf = brute_force_T(m, n)
        d_wall = det_wall_digraph(m, n)
        d_grid = (2 ** ((m - 1) * (n - 1))) * det_grid_digraph(m, n)
        e_int = ((m - 1) * (n - 1) + 1) // 2
        d_even = (4 ** e_int) * det_even_full(m, n)
        t_m = T_master(m, n)
        assert t_bf == d_wall == d_grid == d_even == t_m, (
            f"Mismatch at ({m},{n}): bf={t_bf}, wall={d_wall}, grid={d_grid}, even={d_even}, master={t_m}"
        )
    print(f"  PASS: all {len(small_grids)} small grids match across brute-force and Links 1-4.")

    # 2. Links 1-4 cross-check + symmetry + Conjecture 6 on 1 <= m, n <= 8
    print("[2/5] Links 1-4 cross-check, symmetry T(m,n)=T(n,m), and Conjecture 6 (1 <= m, n <= 8):")
    n_sym_ub = 0
    n_grid_even = 0
    n_wall = 0
    for m in range(1, 9):
        for n in range(1, 9):
            e_int = ((m - 1) * (n - 1) + 1) // 2
            t_m = T_master(m, n)
            t_sym = T_master(n, m)
            assert t_m == t_sym, f"Symmetry failed at ({m},{n})"
            if m <= 6 and n <= 6:
                assert t_m == (4 ** e_int) * det_even_full(m, n)
                assert t_m == (2 ** ((m - 1) * (n - 1))) * det_grid_digraph(m, n)
                n_grid_even += 1
            if m <= 5 and n <= 5:
                assert t_m == det_wall_digraph(m, n)
                n_wall += 1
            ub = 4 ** ((m - 1) * (n - 1))
            assert t_m <= ub, f"Upper bound failed at ({m},{n})"
            assert (t_m == ub) == (m <= 2 or n <= 2), f"Equality iff failed at ({m},{n})"
            n_sym_ub += 1
    print(
        f"  PASS: {n_sym_ub} pairs (1<=m,n<=8) satisfy symmetry and Conjecture 6 (bound + equality iff); "
        f"{n_grid_even} pairs (1<=m,n<=6) cross-checked against Links 2-3; "
        f"{n_wall} pairs (1<=m,n<=5) cross-checked against Link 1."
    )

    # 3. Conjectures 1, 2, 3, 4, 5 for k = 1..18
    print("[3/5] Conjectures 1-5 (rows m = 1..6, k = 1..18):")
    K_MAX = 18
    T_rows = {m: [0] + [T_master(m, k) for k in range(1, K_MAX + 1)] for m in range(1, 7)}

    # Row 1 & Conj 1 (m = 2)
    for k in range(1, K_MAX + 1):
        assert T_rows[1][k] == 1
        assert T_rows[2][k] == 4 ** (k - 1)

    # Conj 2 (m = 3): T(3, k) = 4^(k-1) * A001353(k)
    for k in range(1, K_MAX + 1):
        assert T_rows[3][k] == (4 ** (k - 1)) * tridiag_seq(4, 1, k)

    # Conj 3 (m = 4): closed form + recurrence for k >= 3
    for k in range(1, K_MAX + 1):
        assert T_rows[4][k] == (16 ** (k - 1)) * tridiag_seq(4, 2, k)
    for k in range(3, K_MAX + 1):
        assert T_rows[4][k] == 64 * T_rows[4][k - 1] - 512 * T_rows[4][k - 2]

    # Conj 4 (m = 5): R5 closed form + recurrence for k >= 5
    alpha = R5(0, 1)
    beta = R5(3, -1)
    for k in range(1, K_MAX + 1):
        prod = tridiag_seq_R5(R5(4), alpha, k) * tridiag_seq_R5(R5(4), beta, k)
        assert prod.b == 0
        assert T_rows[5][k] == (16 ** (k - 1)) * prod.a
    for k in range(5, K_MAX + 1):
        assert T_rows[5][k] == (
            256 * T_rows[5][k - 1]
            - 11776 * T_rows[5][k - 2]
            + 65536 * T_rows[5][k - 3]
            - 65536 * T_rows[5][k - 4]
        )

    # Conj 5 (m = 6): closed form + recurrence for k >= 5
    for k in range(1, K_MAX + 1):
        assert T_rows[6][k] == (64 ** (k - 1)) * tridiag_seq(4, 3, k) * tridiag_seq(4, 1, k)
    for k in range(5, K_MAX + 1):
        assert T_rows[6][k] == (
            1024 * T_rows[6][k - 1]
            - 237568 * T_rows[6][k - 2]
            + 12582912 * T_rows[6][k - 3]
            - 150994944 * T_rows[6][k - 4]
        )
    print(f"  PASS: Conjectures 1-5 and all closed forms verified up to k = {K_MAX}.")

    # 4. All 47 official OEIS A400778 inline `data` terms (antidiagonal order through T(2, 9);
    #    separate from the 136-term b-file)
    print("[4/5] Cross-checking all 47 official OEIS A400778 inline `data` terms (through T(2, 9)):")
    oeis_data = [
        1,
        1, 1,
        1, 4, 1,
        1, 16, 16, 1,
        1, 64, 240, 64, 1,
        1, 256, 3584, 3584, 256, 1,
        1, 1024, 53504, 196608, 53504, 1024, 1,
        1, 4096, 798720, 10747904, 10747904, 798720, 4096, 1,
        1, 16384, 11923456, 587202560, 2138112000, 587202560, 11923456, 16384, 1,
        1, 65536,
    ]
    computed = []
    s = 2
    while len(computed) < len(oeis_data):
        for m in range(1, s):
            n = s - m
            computed.append(T_master(m, n))
            if len(computed) == len(oeis_data):
                break
        s += 1
    assert computed == oeis_data, f"OEIS A400778 inline data mismatch!\n{computed}\n!=\n{oeis_data}"
    print(f"  PASS: all {len(oeis_data)} official OEIS A400778 inline `data` terms match identically.")

    # 5. Print summary table for 1 <= m, n <= 6 (displays values already computed in [3/5])
    print("[5/5] Summary table T(m, n) for 1 <= m, n <= 6 (from values computed above):")
    for m in range(1, 7):
        row = " ".join(f"{T_rows[m][n]:>16d}" for n in range(1, 7))
        print(f"  m={m}: {row}")

    print("\nALL CHECKS PASSED (0 failures).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
