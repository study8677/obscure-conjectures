#!/usr/bin/env python3
"""
Independent computational verification of the complete proof of Roldán's Conjecture 1.3
(arXiv:2604.09491): "Graph Energy Maximisation for Integral Circulant Graphs of Order n = p^2 q^3".

Verifies:
  1. Direct DFT adjacency eigenvalues of ICG(p^2 q^3, D) vs Ramanujan-sum formula & matrix norm
     for small prime pairs (3,5), (5,3), (2,3), (3,2) across multiple divisor sets.
  2. Roldán's Theorem 1.1 (Kronecker factorisation) and Theorem 1.2 (closed-form energy, Table 3).
  3. Shifted-monomial matrix decomposition M_p(x+2) = sum x^i alpha^(i), M_q(y+3) = sum y^j beta^(j):
     - Exact polynomial identities
     - Global sign alignment (-1)^(a+b+1) (alpha^(i) X* (beta^(j))^T)_{a,b} >= 0 for all i, j, a, b
     - Strict unique maximality of D* for ALL 12 coefficient matrices (i, j) across all 2048 masks
     - Exact minimum gaps at (p0=2, q0=3) and (p0=3, q0=3)
  4. Sharpness at q = 2: exact tie E(8 p^2, D') = E(8 p^2, D*) with distinct spectra (non-isomorphic).
  5. Exhaustive verification across extreme prime pairs (small, large, asymmetric p >> q, q >> p).
"""

import math
import sys


# ---------- 1. Direct DFT & Ramanujan sum ----------

def direct_icg_energy(p: int, q: int, exps_set: set[tuple[int, int]]) -> int:
    """Compute E(p^2 q^3, D) directly from the adjacency spectrum of the circulant graph."""
    n = (p ** 2) * (q ** 3)
    D = {(p ** c) * (q ** f) for (c, f) in exps_set}
    S = [x for x in range(1, n) if math.gcd(x, n) in D]
    total = 0
    for j in range(n):
        lam = sum(math.cos(2.0 * math.pi * j * x / n) for x in S)
        ilam = round(lam)
        assert abs(lam - ilam) < 1e-6, f"Non-integer eigenvalue {lam} at j={j}"
        total += abs(ilam)
    return total


def A_mat(p: int) -> list[list[int]]:
    return [
        [0, -1, 1],
        [-p, p - 1, 1],
        [p * (p - 1), p - 1, 1],
    ]


def B_mat(q: int) -> list[list[int]]:
    return [
        [0, 0, -1, 1],
        [0, -q, q - 1, 1],
        [-q * q, q * (q - 1), q - 1, 1],
        [q * q * (q - 1), q * (q - 1), q - 1, 1],
    ]


def Mp_mat(p: int) -> list[list[int]]:
    phi = [p * (p - 1), p - 1, 1]
    A = A_mat(p)
    return [[phi[a] * A[a][c] for c in range(3)] for a in range(3)]


def Mq_mat(q: int) -> list[list[int]]:
    phi = [q * q * (q - 1), q * (q - 1), q - 1, 1]
    B = B_mat(q)
    return [[phi[b] * B[b][f] for f in range(4)] for b in range(4)]


def mat_mul(U: list[list[int]], V: list[list[int]]) -> list[list[int]]:
    m, k, n = len(U), len(V), len(V[0])
    return [[sum(U[i][t] * V[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def transpose(U: list[list[int]]) -> list[list[int]]:
    return [[U[i][j] for i in range(len(U))] for j in range(len(U[0]))]


def l1_norm(M: list[list[int]]) -> int:
    return sum(abs(v) for row in M for v in row)


PROPER_EXPS = [(c, f) for c in range(3) for f in range(4) if (c, f) != (2, 3)]
D_STAR = {(0, 0), (2, 0), (1, 1), (0, 2), (2, 2), (1, 3)}
D_TIE = {(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (2, 2), (1, 3)}
D_STAR_MASK = sum(1 << i for i, e in enumerate(PROPER_EXPS) if e in D_STAR)


def exps_to_X(exps_set: set[tuple[int, int]]) -> list[list[int]]:
    return [[1 if (c, f) in exps_set else 0 for f in range(4)] for c in range(3)]


def mask_to_X(mask: int) -> list[list[int]]:
    X = [[0] * 4 for _ in range(3)]
    for i, (c, f) in enumerate(PROPER_EXPS):
        if (mask >> i) & 1:
            X[c][f] = 1
    return X


def matrix_energy(p: int, q: int, X: list[list[int]]) -> int:
    return l1_norm(mat_mul(mat_mul(Mp_mat(p), X), transpose(Mq_mat(q))))


def roldan_formula_7(p: int, q: int) -> int:
    return (
        (5 * p * p - 8 * p + 4) * (q - 1) * (3 * q * q - 2 * q + 1)
        + (p - 1) * (2 * p - 1) * (q ** 3 - 2 * q * q + 2 * q - 2)
        + (p * p - 2 * p + 2) * (q - 1) * (q * q + 1)
        + (p - 1) * (q ** 3)
    )


# ---------- 2. Shifted-monomial coefficient matrices ----------

ALPHA_P2 = [
    [[0, -2, 2], [-2, 1, 1], [2, 1, 1]],
    [[0, -3, 3], [-3, 2, 1], [3, 1, 0]],
    [[0, -1, 1], [-1, 1, 0], [1, 0, 0]],
]

ALPHA_P3 = [
    [[0, -6, 6], [-6, 4, 2], [6, 2, 1]],
    [[0, -5, 5], [-5, 4, 1], [5, 1, 0]],
    [[0, -1, 1], [-1, 1, 0], [1, 0, 0]],
]

BETA_Q3 = [
    [[0, 0, -18, 18], [0, -18, 12, 6], [-18, 12, 4, 2], [18, 6, 2, 1]],
    [[0, 0, -21, 21], [0, -21, 16, 5], [-21, 16, 4, 1], [21, 5, 1, 0]],
    [[0, 0, -8, 8], [0, -8, 7, 1], [-8, 7, 1, 0], [8, 1, 0, 0]],
    [[0, 0, -1, 1], [0, -1, 1, 0], [-1, 1, 0, 0], [1, 0, 0, 0]],
]


def main() -> None:
    print("=================================================================")
    print("Verification of Roldan's Conjecture 1.3 (arXiv:2604.09491)")
    print("=================================================================\n")

    # Check 1: Direct DFT vs Matrix Energy
    print("[1] Direct DFT adjacency eigenvalues vs matrix energy ||M_p X M_q^T||_1:")
    dft_cases = [
        (3, 5, D_STAR, "D*"),
        (3, 5, {(0, 0)}, "{1}"),
        (3, 5, {(1, 0), (0, 1)}, "{p, q}"),
        (5, 3, D_STAR, "D*"),
        (2, 3, D_STAR, "D*"),
        (3, 2, D_STAR, "D*"),
        (3, 2, D_TIE, "D' (q=2 tie)"),
    ]
    for p, q, ex, label in dft_cases:
        e_dft = direct_icg_energy(p, q, ex)
        e_mat = matrix_energy(p, q, exps_to_X(ex))
        assert e_dft == e_mat, f"Mismatch at ({p},{q}) {label}: {e_dft} != {e_mat}"
        print(f"    (p={p}, q={q}) {label:14s}: DFT = {e_dft:6d}, Matrix = {e_mat:6d}  [OK]")

    # Check 2: Roldan's Table 3 and Theorem 1.2 formula (7)
    print("\n[2] Roldan's Table 3 exact values vs Formula (7) and Matrix Energy:")
    table3 = [
        (3, 5, 8200),
        (3, 7, 24856),
        (5, 7, 87280),
        (5, 11, 370368),
        (7, 11, 799688),
        (11, 13, 3636904),
        (13, 17, 11983136),
    ]
    X_star = exps_to_X(D_STAR)
    for p, q, expected in table3:
        e_f7 = roldan_formula_7(p, q)
        e_mat = matrix_energy(p, q, X_star)
        assert e_f7 == expected and e_mat == expected
        print(f"    (p={p:2d}, q={q:2d}): E* = {e_mat:10d} (Table 3: {expected:10d})  [OK]")

    # Check 3: Polynomial matrix identities
    print("\n[3] Shifted-monomial matrix identities M_p(x+p0) & M_q(y+3):")
    for x in range(10):
        for p0, AL in [(2, ALPHA_P2), (3, ALPHA_P3)]:
            M_exact = Mp_mat(x + p0)
            M_rec = [[sum((x ** i) * AL[i][a][c] for i in range(3)) for c in range(3)] for a in range(3)]
            assert M_exact == M_rec
    for y in range(10):
        M_exact = Mq_mat(y + 3)
        M_rec = [[sum((y ** j) * BETA_Q3[j][b][f] for j in range(4)) for f in range(4)] for b in range(4)]
        assert M_exact == M_rec
    print("    Exact identities verified for M_p(x+2), M_p(x+3), and M_q(y+3).  [OK]")

    # Check 4: Global sign alignment & term-by-term strict maximality for ALL 12 (i, j)
    for label, AL in [("p >= 2, q >= 3 (p0=2, q0=3)", ALPHA_P2), ("p >= 3, q >= 3 (p0=3, q0=3)", ALPHA_P3)]:
        print(f"\n[4] All 12 coefficient matrices for {label}:")
        for i in range(3):
            for j in range(4):
                T_star = mat_mul(mat_mul(AL[i], X_star), transpose(BETA_Q3[j]))
                for a in range(3):
                    for b in range(4):
                        sgn = -1 if (a + b) % 2 == 0 else 1
                        assert sgn * T_star[a][b] >= 0, f"Sign mismatch at ({i},{j},{a},{b})"
                star_norm = l1_norm(T_star)
                min_gap = min(
                    star_norm - l1_norm(mat_mul(mat_mul(AL[i], mask_to_X(m)), transpose(BETA_Q3[j])))
                    for m in range(2048)
                    if m != D_STAR_MASK
                )
                assert min_gap > 0, f"Non-positive gap at ({i},{j}): {min_gap}"
                print(f"    (i={i}, j={j}): aligned=True, ||T*||_1 = {star_norm:5d}, min_gap over 2047 X!=X* = {min_gap:4d}  [OK]")

    # Check 5: Sharpness at q = 2 (global maximality, exact tie, and non-cospectrality)
    print("\n[5] Sharpness at q = 2 (exact tie E(8 p^2, D') = E(8 p^2, D*), global max & non-cospectrality):")
    X_tie = exps_to_X(D_TIE)
    Mq2 = Mq_mat(2)
    q2_bounds = [96, 136, 54]
    for i, bnd in enumerate(q2_bounds):
        mx = max(l1_norm(mat_mul(mat_mul(ALPHA_P2[i], mask_to_X(m)), transpose(Mq2))) for m in range(2048))
        assert mx == bnd, f"q=2 bound mismatch at i={i}: {mx} != {bnd}"
    print("    q=2 shifted coefficient maxima verified across all 2048 masks: [96, 136, 54]  [OK]")
    for p in [3, 5, 7, 11, 13, 101, 1009]:
        e_star = matrix_energy(p, 2, X_star)
        e_tie = matrix_energy(p, 2, X_tie)
        expected = 54 * p * p - 80 * p + 40
        assert e_star == e_tie == expected
        # Compare full weighted eigenvalue multisets {eigenvalue: total multiplicity}
        A, B = A_mat(p), B_mat(2)
        phi_p = [p * (p - 1), p - 1, 1]
        phi_q = [4, 2, 1, 1]
        multiset_s: dict[int, int] = {}
        multiset_t: dict[int, int] = {}
        for a in range(3):
            for b in range(4):
                mult = phi_p[a] * phi_q[b]
                lam_s = sum(A[a][c] * B[b][f] for (c, f) in D_STAR)
                lam_t = sum(A[a][c] * B[b][f] for (c, f) in D_TIE)
                multiset_s[lam_s] = multiset_s.get(lam_s, 0) + mult
                multiset_t[lam_t] = multiset_t.get(lam_t, 0) + mult
        assert sum(multiset_s.values()) == 8 * p * p
        assert sum(multiset_t.values()) == 8 * p * p
        assert multiset_s != multiset_t
        # Exact vertex-degree (largest eigenvalue at j = 0, i.e. (a, b) = (2, 3)) difference
        deg_s = sum(A[2][c] * B[3][f] for (c, f) in D_STAR)
        deg_t = sum(A[2][c] * B[3][f] for (c, f) in D_TIE)
        assert deg_s == max(multiset_s) and deg_t == max(multiset_t)
        assert deg_t - deg_s == 2 * ((p - 1) ** 2 + 1) > 0
        print(f"    p={p:4d}, q=2: E(D*) = E(D') = {e_star:9d}, deg(D')-deg(D*) = {deg_t - deg_s:7d} (non-cospectral!)  [OK]")

    # Check 6: Extreme aspect ratio stress test across all 2047 nonempty subsets
    print("\n[6] Exhaustive stress test across extreme prime pairs (all 2047 subsets):")
    stress = [(2, 3), (2, 5), (3, 5), (5, 3), (3, 10**9 + 7), (10**9 + 7, 3), (10**9 + 7, 10**9 + 9)]
    for p, q in stress:
        e_star = matrix_energy(p, q, X_star)
        assert e_star == roldan_formula_7(p, q)
        best_other = max(matrix_energy(p, q, mask_to_X(m)) for m in range(1, 2048) if m != D_STAR_MASK)
        assert best_other < e_star
        print(f"    (p={p}, q={q}): unique D*, gap = {e_star - best_other}  [OK]")

    print("\nALL CHECKS PASSED SUCCESSFULLY!")


if __name__ == "__main__":
    main()
