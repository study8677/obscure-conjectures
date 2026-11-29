#!/usr/bin/env python3
"""
Reproducible Verification Script for the Disproof of the Distance Laplacian
and Distance Signless Laplacian Brouwer-Type Conjectures.

Verifies:
  1. Exact shortest-path distance matrices, transmissions, and Wiener indices
     for the three infinite counterexample families:
       - Paths P_n (n >= 4)
       - Non-path broom trees B_{n-2, 2} (n >= 5)
       - Non-tree unicyclic lollipops L_{n-3, 3} (n >= 5)
  2. Theorem A (Rayleigh Quotient Disproof at r = n - 2 for D^L):
     exact integer Rayleigh lower bounds + floating-point NumPy eigensum checks
  3. Theorem B (Simultaneous Omega(n^3) Schur-Horn Disproof for BOTH D^L and D^Q):
     exact integer diagonal excesses (paths, brooms, lollipops) + floating-point
     NumPy eigensum checks (brooms and lollipops)
  4. Faddeev-LeVerrier integer characteristic polynomial (verifying constant
     and trace coefficients) and exact rational Ky Fan variational lower-bound
     certificates (fractions.Fraction) for 7 small counterexamples
     (P_4, P_5, B_{3,2}, L_{2,3}, S_{3,3}, K_3+[2,2,1], UC(6,1))
  5. Finite floating-point numerical scans (1e-9 tolerance) on all connected
     graphs with 3 <= n <= 7 (Graph Atlas, including 2-connected graphs) and all
     non-isomorphic trees on n = 4..12 vertices.
"""

from fractions import Fraction
from math import comb
import numpy as np
import networkx as nx


# ---------------------------------------------------------------------------
# 1. Exact Graph Constructions (matching lean/Disproof.lean 0-indexed Fin n)
# ---------------------------------------------------------------------------

def make_path(n: int) -> nx.Graph:
    return nx.path_graph(n)


def make_broom(n: int) -> nx.Graph:
    """B_{n-2, 2}: path 0 - 1 - ... - (n-2) plus leaf (n-3) - (n-1). Non-path tree for n >= 4."""
    assert n >= 4
    G = nx.path_graph(n - 1)
    G.add_edge(n - 3, n - 1)
    return G


def make_lollipop(n: int) -> nx.Graph:
    """L_{n-3, 3}: path 0 - 1 - ... - (n-1) plus chord (n-3) - (n-1). Non-tree unicyclic for n >= 4."""
    assert n >= 4
    G = nx.path_graph(n)
    G.add_edge(n - 3, n - 1)
    return G


def distance_matrix_int(G: nx.Graph) -> list[list[int]]:
    n = G.number_of_nodes()
    dist = dict(nx.all_pairs_shortest_path_length(G))
    return [[int(dist[i][j]) for j in range(n)] for i in range(n)]


def distance_laplacian_int(D: list[list[int]], signless: bool = False) -> tuple[list[list[int]], list[int], int]:
    n = len(D)
    Tr = [sum(row) for row in D]
    W = sum(Tr) // 2
    assert sum(Tr) == 2 * W
    if signless:
        M = [[(Tr[i] if i == j else 0) + D[i][j] for j in range(n)] for i in range(n)]
    else:
        M = [[(Tr[i] if i == j else 0) - D[i][j] for j in range(n)] for i in range(n)]
    return M, Tr, W


# ---------------------------------------------------------------------------
# 2. Exact Integer Faddeev-LeVerrier & Exact Rational Ky Fan Certificates
# ---------------------------------------------------------------------------

def exact_charpoly(M: list[list[int]]) -> list[int]:
    """Exact integer characteristic polynomial det(xI - M) via Faddeev-LeVerrier."""
    n = len(M)
    c = [0] * (n + 1)
    c[n] = 1
    B = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        if k == 1:
            Mk = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        else:
            Mk = [
                [sum(M[i][t] * B[t][j] for t in range(n)) + (c[n - k + 1] if i == j else 0) for j in range(n)]
                for i in range(n)
            ]
        tr = sum(M[i][t] * Mk[t][i] for i in range(n) for t in range(n))
        assert tr % k == 0
        c[n - k] = -tr // k
        B = Mk
    return c[::-1]


def exact_rational_kyfan_cert(M_int: list[list[int]], r: int, W: int) -> tuple[int, Fraction, Fraction]:
    """
    Construct an explicit integer matrix V (n x r) approximating the top r eigenvectors
    and evaluate tr((V^T V)^{-1} V^T M V) in exact rational arithmetic (Fraction).
    By Ky Fan's variational principle, U_r(M) >= tr((V^T V)^{-1} V^T M V).
    """
    n = len(M_int)
    _, vecs = np.linalg.eigh(np.array(M_int, dtype=float))
    Q = vecs[:, -r:]
    rhs = Fraction(W + comb(r + 2, 3))
    for scale in (10, 100, 1000):
        V = [[int(round(Q[i, j] * scale)) for j in range(r)] for i in range(n)]
        G = [[Fraction(sum(V[k][i] * V[k][j] for k in range(n))) for j in range(r)] for i in range(r)]
        MV = [[sum(M_int[i][k] * V[k][j] for k in range(n)) for j in range(r)] for i in range(n)]
        H = [[Fraction(sum(V[k][i] * MV[k][j] for k in range(n))) for j in range(r)] for i in range(r)]
        aug = [G[i][:] + H[i][:] for i in range(r)]
        singular = False
        for col in range(r):
            piv = next((row for row in range(col, r) if aug[row][col] != 0), None)
            if piv is None:
                singular = True
                break
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            for j in range(col, 2 * r):
                aug[col][j] /= pv
            for row in range(r):
                if row != col and aug[row][col] != 0:
                    fac = aug[row][col]
                    for j in range(col, 2 * r):
                        aug[row][j] -= fac * aug[col][j]
        if singular:
            continue
        tr_val = sum(aug[i][r + i] for i in range(r))
        if tr_val > rhs:
            return scale, tr_val, tr_val - rhs
    raise AssertionError("Failed to build rational Ky Fan certificate")


def eval_max_violation(G: nx.Graph, signless: bool = False) -> tuple[int, int, float, int]:
    D = distance_matrix_int(G)
    M, _, W = distance_laplacian_int(D, signless=signless)
    n = len(D)
    diam = max(max(row) for row in D)
    eigs = np.sort(np.linalg.eigvalsh(np.array(M, dtype=float)))[::-1]
    cs = np.cumsum(eigs)
    best_diff, best_r = max((float(cs[r - 1] - (W + comb(r + 2, 3))), r) for r in range(1, n + 1))
    return diam, W, best_diff, best_r


# ---------------------------------------------------------------------------
# 3. Run All Verifications
# ---------------------------------------------------------------------------

def main() -> None:
    print("=== 1. Verify Exact Formulas & Theorem A (Rayleigh Bound at r = n - 2) ===")
    for n in [4, 5, 6, 7, 8, 9, 10, 15, 20, 30]:
        families = [("P_n", make_path(n), comb(n + 1, 3))]
        if n >= 5:
            families.append(("B_{n-2,2}", make_broom(n), comb(n + 1, 3) - (n - 3)))
            families.append(("L_{n-3,3}", make_lollipop(n), comb(n + 1, 3) - (n - 2)))
        for name, G, W_formula in families:
            D = distance_matrix_int(G)
            DL, Tr, W = distance_laplacian_int(D, signless=False)
            assert W == W_formula, f"Wiener mismatch for {name} n={n}"
            a, b = n // 2 - 1, n // 2
            assert D[a][b] == 1
            rayleigh_2 = Tr[a] + Tr[b] + 2 * D[a][b]
            gap_2 = 2 * W - 2 * comb(n, 3) - rayleigh_2
            assert gap_2 > 0, f"Rayleigh gap failed for {name} n={n}: {gap_2}"
            eigs = np.sort(np.linalg.eigvalsh(np.array(DL, dtype=float)))[::-1]
            exact_gap = float(eigs[: n - 2].sum() - (W + comb(n, 3)))
            assert exact_gap >= gap_2 / 2 - 1e-9
            if n in (4, 5, 6, 10, 20):
                print(
                    f"  {name:10s} n={n:2d}: W={W:4d}, exact Rayleigh lower bound = +{gap_2/2:6.2f}, "
                    f"numerical U_{{n-2}} excess = +{exact_gap:7.4f}"
                )
    print("  [OK] Theorem A verified for all tested orders.\n")

    print("=== 2. Verify Theorem B (Simultaneous Omega(n^3) Schur-Horn Disproof for D^L and D^Q) ===")
    for m in range(3, 12):
        n, r = 3 * m, 2 * m
        S = [i for i in range(n) if i < m or i >= 2 * m]
        assert len(S) == r
        # Path
        Gp = make_path(n)
        Dp = distance_matrix_int(Gp)
        _, Trp, Wp = distance_laplacian_int(Dp)
        excess_p = sum(Trp[i] for i in S) - (Wp + comb(r + 2, 3))
        assert 6 * excess_p == m * (5 * m * m - 12 * m - 5) and excess_p > 0
        # Broom & Lollipop (m >= 4)
        if m >= 4:
            Gb = make_broom(n)
            Db = distance_matrix_int(Gb)
            _, Trb, Wb = distance_laplacian_int(Db)
            excess_b = sum(Trb[i] for i in S) - (Wb + comb(r + 2, 3))
            assert 6 * excess_b == 5 * m**3 - 12 * m**2 - 17 * m + 18 and excess_b > 0

            Gl = make_lollipop(n)
            Dl = distance_matrix_int(Gl)
            _, Trl, Wl = distance_laplacian_int(Dl)
            excess_l = sum(Trl[i] for i in S) - (Wl + comb(r + 2, 3))
            assert 6 * excess_l == 5 * m**3 - 12 * m**2 - 17 * m + 12 and excess_l > 0

            # Also verify actual D^L and D^Q eigenvalues both exceed RHS by >= diagonal excess
            for signless in (False, True):
                for M_mat, W_val, diag_ex in [
                    (distance_laplacian_int(Db, signless)[0], Wb, excess_b),
                    (distance_laplacian_int(Dl, signless)[0], Wl, excess_l),
                ]:
                    eigs = np.sort(np.linalg.eigvalsh(np.array(M_mat, dtype=float)))[::-1]
                    spec_ex = float(eigs[:r].sum() - (W_val + comb(r + 2, 3)))
                    assert spec_ex >= diag_ex - 1e-8
            if m in (4, 5, 8, 11):
                print(
                    f"  m={m:2d} (n={n:2d}, r={r:2d}): diag excess  P={excess_p:4d}, "
                    f"B={excess_b:4d}, L={excess_l:4d}  [both D^L and D^Q exceed RHS]"
                )
        else:
            print(f"  m={m:2d} (n={n:2d}, r={r:2d}): diag excess  P={excess_p:4d}")
    print("  [OK] Theorem B verified for both D^L and D^Q.\n")

    print("=== 3. Exact Rational Ky Fan Lower-Bound Certificates for Key Small Counterexamples (D^L) ===")
    small_cases = [
        ("P_4 (diam 3)", make_path(4), 2),
        ("P_5 (diam 4)", make_path(5), 3),
        ("B_{3,2} = S_{1,2} (diam 3, non-path tree)", make_broom(5), 3),
        ("L_{2,3} (diam 3, unicyclic)", make_lollipop(5), 3),
        ("Double star S_{3,3} (diam 3, n=8 tree)", nx.Graph([(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7)]), 5),
        ("Sunlet K_3+[2,2,1] (diam 3, n=8 unicyclic)", nx.Graph([(0,1),(1,2),(2,0),(0,3),(0,4),(1,5),(1,6),(2,7)]), 4),
        ("Uniform caterpillar UC(6,1) (diam 7, n=12)", nx.Graph([(i, i+1) for i in range(5)] + [(i, 6+i) for i in range(6)]), 7),
    ]
    for label, G, r in small_cases:
        D = distance_matrix_int(G)
        DL, _, W = distance_laplacian_int(D, signless=False)
        cp = exact_charpoly(DL)
        assert cp[-1] == 0 and cp[1] == -2 * W
        scale, tr_val, margin = exact_rational_kyfan_cert(DL, r, W)
        assert margin > 0
        print(f"  {label:44s} r={r}: lower_bound={tr_val} (~{float(tr_val):.6f}) > {W+comb(r+2,3)} (exact margin = {margin}, scale={scale})")
    print("  [OK] All exact rational Ky Fan lower-bound certificates verified.\n")

    print("=== 4. Finite Numerical Scans (1e-9 tol): Graph Atlas (n <= 7) & All Trees (n = 4..12) ===")
    diam2_viols = []
    two_conn_total = 0
    two_conn_viols = 0
    for G in nx.graph_atlas_g():
        if G.number_of_nodes() >= 3 and nx.is_connected(G):
            diam, W, diff, r = eval_max_violation(G)
            if diam == 2 and diff > 1e-9:
                diam2_viols.append((G.number_of_nodes(), G.number_of_edges(), r, round(diff, 6)))
            if nx.node_connectivity(G) >= 2:
                two_conn_total += 1
                if diff > 1e-9:
                    two_conn_viols += 1
    assert diam2_viols == [(4, 3, 2, 1.0), (5, 4, 3, 1.0)], f"Unexpected diam-2 viols: {diam2_viols}"
    assert two_conn_viols == 0
    print(f"  Graph Atlas (n<=7) diam=2 exceptions: {diam2_viols} (matches Huang arXiv:2606.06945 v1 Theorem 4.8)")
    print(f"  Graph Atlas (n<=7) 2-connected numerical violations (>1e-9): {two_conn_viols}/{two_conn_total}")

    for n in range(4, 13):
        total = 0
        viols = 0
        for T in nx.nonisomorphic_trees(n):
            total += 1
            _, _, diff, _ = eval_max_violation(T)
            if diff > 1e-9:
                viols += 1
        print(f"  All non-isomorphic trees n={n:2d}: {viols:3d}/{total:3d} ({100.0*viols/total:5.1f}%) violate D^L inequality")

    print("\nALL CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
