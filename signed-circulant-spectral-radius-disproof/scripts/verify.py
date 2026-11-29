#!/usr/bin/env python3
"""
Independent verification script for the disproof of Conjecture 28
(Period-8 Global Optimality on Signed Circulants C_{8m}(1, 2))
from Vaibhav Suvagiya, arXiv:2607.17343v2 (Sep 22, 2026), Section 12.3.

Verifies:
1. Exact algebraic root r_* of f(x) = x^4 - 2x^3 - 6x^2 + 12x - 4 = 0, exact rational bracket
   279/100 < 27936/10000 < r_* < 27937/10000, and exact Bloch monotonicity bounds at x_0 = 68/25.
2. Exact entrywise support and sign validity of A_{tilde{sigma}^{(8)}_m} on C_{8m}(1, 2)
   (including triangle-sign preservation and Hamilton-cycle holonomy alpha = -1), plus numerical
   spectral radius comparison rho(A_{tilde{sigma}^{(8)}_m}) < r_* for EVERY m = 1, 2, ..., 32.
3. Exact orthogonal anti-symmetry Phi^T Phi = I and Phi^T A Phi = -A for EVERY m = 1, 2, ..., 12.
4. Exact pure-integer 10x10 KYP LDL^T certificate in Z[X]/(f(X)) matching lean/Disproof.lean.
5. Exact pure-integer n = 32 Gram-plus-residual certificate (44640000 I - 16000000 A_32 = C C^T + R,
   with R symmetric and strictly diagonally dominant, min margin 3443) AND exact rational LDL^T
   factorizations of both (279/100)I - A_32 > 0 and (279/100)I + A_32 > 0.
"""

from fractions import Fraction
import math
import numpy as np

PAT8 = [1, 1, -1, 1, -1, -1, 1, -1]


def f_poly(x):
    return x**4 - 2 * x**3 - 6 * x**2 + 12 * x - 4


def bloch_P(x, s):
    return x**8 - 16 * x**6 + 80 * x**4 - 128 * x**2 + 38 + s * (-2 * x**4 + 16 * x**2 - 13) + s**2


def bloch_dPds(x, s):
    return 2 * s - 2 * x**4 + 16 * x**2 - 13


def build_adj(m: int, twisted: bool = True) -> np.ndarray:
    n = 8 * m
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        j1 = (i + 1) % n
        s1 = -1 if (twisted and i == n - 1) else 1
        A[i, j1] = A[j1, i] = s1
        j2 = (i + 2) % n
        s2 = PAT8[i % 8] * (-1 if (twisted and i >= n - 2) else 1)
        A[i, j2] = A[j2, i] = s2
    return A


def verify_exact_signing(m: int, A: np.ndarray, expected_holonomy: int):
    """Verify exact entrywise support on C_{8m}(1, 2), symmetry, +-1 edge signs,
    exact triangle-sign preservation against PAT8, and Hamilton-cycle holonomy."""
    n = 8 * m
    assert A.shape == (n, n)
    assert np.array_equal(A, A.T)
    for i in range(n):
        nbrs = {(i + 1) % n, (i - 1) % n, (i + 2) % n, (i - 2) % n}
        assert len(nbrs) == 4 and i not in nbrs
        for j in range(n):
            val = int(A[i, j])
            if j in nbrs:
                assert val in (-1, 1), f"Non +-1 edge entry at ({i},{j}): {val}"
            else:
                assert val == 0, f"Nonzero non-edge entry at ({i},{j}): {val}"
    # Check every triangle T_i = (i, i+1, i+2) has sign PAT8[i % 8]
    for i in range(n):
        tau_i = int(A[i, (i + 1) % n]) * int(A[(i + 1) % n, (i + 2) % n]) * int(A[i, (i + 2) % n])
        assert tau_i == PAT8[i % 8], f"Triangle sign mismatch at i={i}"
    # Check Hamilton-cycle holonomy
    hol = 1
    for i in range(n):
        hol *= int(A[i, (i + 1) % n])
    assert hol == expected_holonomy, f"Holonomy mismatch: got {hol}, expected {expected_holonomy}"


def build_phi(m: int) -> np.ndarray:
    n = 8 * m
    P = np.zeros((n, n), dtype=int)
    for i in range(n):
        j = (i + 4) % n
        sgn = (1 if i % 2 == 0 else -1) * (1 if i + 4 < n else -1)
        P[j, i] = sgn
    return P


def zr_add(a, b):
    return [a[i] + b[i] for i in range(4)]


def zr_smul(s, a):
    return [s * x for x in a]


def zr_mul(a, b):
    p = [0] * 7
    for i in range(4):
        for j in range(4):
            p[i + j] += a[i] * b[j]
    for deg in range(6, 3, -1):
        c = p[deg]
        p[deg] = 0
        p[deg - 1] += 2 * c
        p[deg - 2] += 6 * c
        p[deg - 3] -= 12 * c
        p[deg - 4] += 4 * c
    return p[:4]


def interval_lb_10000(a, lo=27936, hi=27937):
    t0 = a[0] * (10000**3)
    t1 = (a[1] * lo if a[1] >= 0 else a[1] * hi) * (10000**2)
    t2 = (a[2] * (lo**2) if a[2] >= 0 else a[2] * (hi**2)) * 10000
    t3 = a[3] * (lo**3) if a[3] >= 0 else a[3] * (hi**3)
    return t0 + t1 + t2 + t3


def verify_root_and_bloch_bounds():
    roots = sorted(r.real for r in np.roots([1, -2, -6, 12, -4]) if abs(r.imag) < 1e-12)
    r_star = roots[-1]
    assert f_poly(Fraction(279, 100)) == Fraction(-6766519, 100000000) < 0
    assert f_poly(Fraction(27936, 10000)) == Fraction(-12930244, 152587890625) < 0
    assert f_poly(Fraction(27937, 10000)) == Fraction(18013867428961, 10000000000000000) > 0
    # Exact Bloch monotonicity threshold x_0 = 68/25 = 2.72
    x0 = Fraction(68, 25)
    assert bloch_P(x0, Fraction(-2)) == Fraction(-184210024124, 152587890625) < 0
    assert bloch_dPds(x0, Fraction(2)) == Fraction(-38377, 390625) < 0
    print(f"[1] Roots of f(x) = x^4 - 2x^3 - 6x^2 + 12x - 4: {[round(float(r), 12) for r in roots]}")
    print(f"    r_* = {r_star:.16f}")
    print("    Exact rational brackets verified: 279/100 < 27936/10000 < r_* < 27937/10000")
    print("    Exact Bloch bounds verified: P(68/25, -2) < 0 and dP/ds(68/25, 2) = -38377/390625 < 0")
    return float(r_star)


def verify_spectra_and_symmetry(r_star: float):
    print("\n[2] Exact signing validity & spectral radius check for EVERY m = 1, 2, ..., 32:")
    print(f"    {'m':>3s} {'n':>4s} {'rho(sigma^(8))':>18s} {'rho(twisted)':>18s} {'gap (r_* - rho)':>16s} {'rho_-(n)':>16s}")
    display_ms = {1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 32}
    for m in range(1, 33):
        n = 8 * m
        A_pos = build_adj(m, twisted=False)
        A_neg = build_adj(m, twisted=True)
        verify_exact_signing(m, A_pos, expected_holonomy=+1)
        verify_exact_signing(m, A_neg, expected_holonomy=-1)
        rho_pos = float(np.max(np.abs(np.linalg.eigvalsh(A_pos))))
        rho_neg = float(np.max(np.abs(np.linalg.eigvalsh(A_neg))))
        rho_minus = 2.0 * math.sqrt(math.cos(math.pi / n) ** 2 + math.cos(2 * math.pi / n) ** 2)
        assert abs(rho_pos - r_star) < 1e-12, f"Untwisted mismatch at m={m}"
        assert rho_neg < r_star - 1e-12, f"Twisted failed to beat r_* at m={m}"
        if m <= 12:
            P = build_phi(m)
            assert np.array_equal(P.T @ P, np.eye(n, dtype=int))
            assert np.array_equal(P.T @ A_neg @ P, -A_neg)
        if m in display_ms:
            print(f"    {m:3d} {n:4d} {rho_pos:18.14f} {rho_neg:18.14f} {r_star - rho_neg:16.6e} {rho_minus:16.12f}")
    print("    PASSED: Exact entrywise support, +-1 signs, triangle-sign preservation, holonomy, and rho < r_* for ALL m = 1..32.")
    print("    PASSED: Exact orthogonal anti-symmetry Phi^T Phi = I and Phi^T A_twisted Phi = -A_twisted for ALL m = 1..12.")


def verify_kyp_certificate():
    print("\n[3] Verifying exact pure-integer 10x10 KYP LDL^T certificate in Z[X]/(f(X)):")
    kypM5 = 262088497495123440
    kypMult = [
        262088497495123440, 81902655467226075, 327610621868904300,
        17472566499674896, 1092035406229681, 7795612656012,
        5086896240, 141330075, 91129519295940,
    ]
    kypP = [
        [9, -19, -2, 3], [18, -13, -3, 2], [-64, 46, 12, -7],
        [187, -415, -43, 60], [-10, 8, 2, -1], [30, -32, -6, 5],
        [-327, 293, 76, -33], [-350, 1285, 614, -299], [-4344, 5994, -648, -183],
    ]
    kypKer = [
        [17, -13, -3, 2], [1, 0, 0, 0], [1, 0, 0, 0], [17, -13, -3, 2],
        [35, -27, -6, 4], [-29, 20, 5, -3], [-29, 20, 5, -3],
        [35, -27, -6, 4], [17, -13, -3, 2], [1, 0, 0, 0],
    ]
    kypU_entries = {
        (0, 0): [1, 0, 0, 0], (0, 2): [-17, 13, 3, -2],
        (1, 1): [4, 0, 0, 0], (1, 2): [4, -10, 0, 1], (1, 3): [4, -10, 0, 1],
        (2, 2): [1, 0, 0, 0], (2, 3): [209, -464, -48, 67], (2, 4): [-78, 173, 18, -25],
        (3, 3): [15, 0, 0, 0], (3, 4): [-50, 30, 10, -5], (3, 5): [-51, 41, 8, -7],
        (4, 4): [20, 0, 0, 0], (4, 5): [86, -116, -18, 17], (4, 6): [-42, 72, 6, -9],
        (5, 5): [205, 0, 0, 0], (5, 6): [-139, -14, 14, -5], (5, 7): [154, -224, -22, 43],
        (6, 6): [1121, 0, 0, 0], (6, 7): [1138, -1840, 220, 101], (6, 8): [3391, -4811, -363, 562],
        (7, 7): [2876, 0, 0, 0], (7, 8): [-8720, 3714, 1464, -705], (7, 9): [14832, -9494, -2316, 1463],
        (8, 8): [1, 0, 0, 0], (8, 9): [-17, 13, 3, -2],
    }
    kypU = [[kypU_entries.get((k, i), [0, 0, 0, 0]) for i in range(10)] for k in range(9)]

    Q5 = [
        [[-9, 24, 2, -3], [-5, 0, 0, 0]],
        [[-5, 0, 0, 0], [-90, 70, 15, -10]],
    ]
    W5 = [[[0, 0, 0, 0] for _ in range(10)] for _ in range(10)]
    for i in range(8):
        W5[i][i] = [0, 5, 0, 0]
        if i + 1 < 8:
            W5[i][i + 1] = W5[i + 1][i] = [-5, 0, 0, 0]
        if i + 2 < 8:
            W5[i][i + 2] = W5[i + 2][i] = [-5 * PAT8[i], 0, 0, 0]
    W5[6][8] = W5[8][6] = [-5, 0, 0, 0]
    W5[7][8] = W5[8][7] = [-5, 0, 0, 0]
    W5[7][9] = W5[9][7] = [5, 0, 0, 0]
    for a in range(2):
        for b in range(2):
            W5[a][b] = zr_add(W5[a][b], zr_smul(-1, Q5[a][b]))
            W5[8 + a][8 + b] = zr_add(W5[8 + a][8 + b], Q5[a][b])

    for i in range(10):
        for j in range(10):
            lhs = zr_smul(kypM5, W5[i][j])
            rhs = [0, 0, 0, 0]
            for k in range(9):
                rhs = zr_add(rhs, zr_smul(kypMult[k], zr_mul(kypP[k], zr_mul(kypU[k][i], kypU[k][j]))))
            assert lhs == rhs, f"KYP mismatch at ({i},{j})"

    for k in range(9):
        tot = [0, 0, 0, 0]
        for i in range(10):
            tot = zr_add(tot, zr_mul(kypU[k][i], kypKer[i]))
        assert tot == [0, 0, 0, 0], f"Kernel mismatch at k={k}"
        lb = interval_lb_10000(kypP[k])
        assert lb > 0, f"Interval LB <= 0 at k={k}"

    print("    PASSED: All 100 entries of kypM5 * W5 = sum_{k=0}^8 kypMult[k] * kypP[k] * U_k U_k^T match in Z[X]/(f(X)).")
    print("    PASSED: All 9 rows annihilate kypKer (with kypKer[1] = kypKer[9] = 1) and have strictly positive interval LBs.")


def verify_n32_certificates():
    print("\n[4] Verifying concrete n = 32 (m = 4) certificates for q = 279/100:")
    A32 = build_adj(4, twisted=True)
    c32_cols = [
        [(0, 6677), (1, -2396), (2, -2396), (30, 2396), (31, 2396)],
        [(1, 6232), (2, -3489), (3, -2568), (30, 922), (31, -1646)],
        [(2, 5163), (3, -4834), (4, 3099), (30, 1735)],
        [(3, 3823), (4, -267), (5, -4185), (30, 2813), (31, -1105)],
        [(4, 5908), (5, -2897), (6, 2708), (30, -783), (31, -50)],
        [(5, 4321), (6, -1887), (7, 3703), (30, 2199), (31, -1104)],
        [(6, 5803), (7, -1553), (8, -2757), (30, 1081), (31, -336)],
        [(7, 5334), (8, -3802), (9, 3000), (30, -1212), (31, 669)],
        [(8, 4745), (9, -968), (10, -3372), (30, -344), (31, 341)],
        [(9, 5886), (10, -3273), (11, -2718), (30, 561), (31, -285)],
        [(10, 4743), (11, -5250), (12, 3374), (30, 143), (31, 46)],
        [(11, 3103), (12, 551), (13, -5157), (30, 734), (31, -172)],
        [(12, 5735), (13, -2294), (14, 2790), (30, -155), (31, -10)],
        [(13, 3566), (14, -2692), (15, 4486), (30, 962), (31, -256)],
        [(14, 5436), (15, -722), (16, -2943), (30, 556), (31, -121)],
        [(15, 4892), (16, -3705), (17, 3271), (30, -800), (31, 216)],
        [(16, 4710), (17, -824), (18, -3397), (30, -282), (31, 95)],
        [(17, 5762), (18, -3263), (19, -2777), (30, 414), (31, -109)],
        [(18, 4732), (19, -5296), (20, 3381), (30, 83), (31, -8)],
        [(19, 2969), (20, 642), (21, -5388), (30, 535), (31, -116)],
        [(20, 5721), (21, -2192), (22, 2797), (30, -109), (31, 17)],
        [(21, 3277), (22, -3012), (23, 4883), (30, 806), (31, -179)],
        [(22, 5261), (23, -246), (24, -3041), (30, 520), (31, -112)],
        [(23, 4547), (24, -3683), (25, 3519), (30, -838), (31, 186)],
        [(24, 4665), (25, -652), (26, -3430), (30, -323), (31, 74)],
        [(25, 5636), (26, -3235), (27, -2839), (30, 486), (31, -107)],
        [(26, 4727), (27, -5327), (28, 3385), (30, 98), (31, -20)],
        [(27, 2852), (28, 712), (29, -5609), (30, 667), (31, -144)],
        [(28, 5711), (29, -2102), (30, 2660), (31, 30)],
        [(29, 2948), (30, -2261), (31, 5174)],
        [(30, 960), (31, -401)],
        [(31, 2384)],
    ]
    C = np.zeros((32, 32), dtype=np.int64)
    for col_idx, entries in enumerate(c32_cols):
        for r_idx, w in entries:
            C[r_idx, col_idx] = w
    R = 44640000 * np.eye(32, dtype=np.int64) - 16000000 * A32.astype(np.int64) - (C @ C.T)
    assert np.array_equal(R, R.T)
    margins = [int(R[i, i] - np.sum(np.abs(R[i, :])) + abs(R[i, i])) for i in range(32)]
    assert min(margins) > 0
    print(f"    PASSED (integer Gram factor + strictly diagonally dominant residual): min row margin = {min(margins)} > 0 (nnz(C) = {np.count_nonzero(C)})")

    # Independent exact rational LDL^T factorizations of BOTH (279/100)I - A_32 and (279/100)I + A_32
    q = Fraction(279, 100)
    for label, sgn in [("qI - A_32", -1), ("qI + A_32", +1)]:
        M = [[(q if i == j else Fraction(0)) + Fraction(sgn * int(A32[i, j])) for j in range(32)] for i in range(32)]
        L = [[Fraction(1 if i == j else 0) for j in range(32)] for i in range(32)]
        D = [Fraction(0)] * 32
        for j in range(32):
            D[j] = M[j][j] - sum(L[j][k] ** 2 * D[k] for k in range(j))
            assert D[j] > 0, f"Non-positive pivot at j={j}"
            for i in range(j + 1, 32):
                L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
        for i in range(32):
            for j in range(32):
                val = sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1))
                assert val == M[i][j]
        print(f"    PASSED (exact rational LDL^T for {label}): all 32 pivots > 0, min D = {min(float(d) for d in D):.8f}")


def main():
    r_star = verify_root_and_bloch_bounds()
    verify_spectra_and_symmetry(r_star)
    verify_kyp_certificate()
    verify_n32_certificates()
    print("\nALL INDEPENDENT CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
