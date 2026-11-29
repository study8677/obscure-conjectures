#!/usr/bin/env python3
"""
Self-contained numerical & exact-arithmetic verification suite for:
  1. Universal Transposition-Simulation Lemma (Theorem 1 / Main Conjecture Eq. (6) of arXiv:2506.06089)
     - 100 random Kraus-rank-4 non-unital CPTP qubit channels (Case A)
     - 20 synthetic rank-3 product-kernel PSD Choi matrices (Case B)
  2. Exact rational & 21-term complex SOS dual-SDP disproof of Quantitative Negativity (Theorem 2)
     - Flagship rational witness Lambda_{1/4, 1/2}: N_end >= 1/15 > 1/16 = max N_mid (exact integer certificate)
     - Numerical floating-point primal-dual ADMM SDP evidence (no interval-arithmetic certification)
       for the general-(gamma, eta) sweep and Depol(p) vs AD(gamma) aligned-state examples
"""

from fractions import Fraction
import numpy as np

I2 = np.eye(2, dtype=complex)
SX = np.array([[0, 1], [1, 0]], dtype=complex)
SY = np.array([[0, -1j], [1j, 0]], dtype=complex)
SZ = np.array([[1, 0], [0, -1]], dtype=complex)
SWAP = np.array([[1, 0, 0, 0],
                 [0, 0, 1, 0],
                 [0, 1, 0, 0],
                 [0, 0, 0, 1]], dtype=complex)


def superop_single(kraus):
    return sum(np.kron(K, K.conj()) for K in kraus)


def unnormalized_choi_single(kraus):
    C = np.zeros((4, 4), dtype=complex)
    for K in kraus:
        v = np.concatenate([K[:, 0], K[:, 1]])
        C += np.outer(v, v.conj())
    return C


def choi_tensor_ABApBp(kraus1, kraus2):
    C1 = unnormalized_choi_single(kraus1).reshape(2, 2, 2, 2)
    C2 = unnormalized_choi_single(kraus2).reshape(2, 2, 2, 2)
    return np.einsum('abcd,efgh->aebfcgdh', C1, C2).reshape(16, 16)


def partial_transpose_B(rho):
    return rho.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)


def partial_transpose_ApBp(X):
    return X.reshape(4, 4, 4, 4).transpose(0, 3, 2, 1).reshape(16, 16)


def partial_transpose_Bp(C):
    return C.reshape(2, 2, 2, 2, 2, 2, 2, 2).transpose(0, 1, 2, 7, 4, 5, 6, 3).reshape(16, 16)


def min_eig_pt(rho):
    pt = partial_transpose_B(rho)
    pt = 0.5 * (pt + pt.conj().T)
    return float(np.linalg.eigvalsh(pt)[0])


def proj_simplex(v):
    u = np.sort(v)[::-1]
    cssv = np.cumsum(u) - 1.0
    ind = np.arange(1, len(v) + 1)
    cond = u - cssv / ind > 0
    rho = ind[cond][-1]
    theta = cssv[cond][-1] / float(rho)
    return np.maximum(v - theta, 0.0)


def proj_spectraplex(A):
    A = 0.5 * (A + A.conj().T)
    w, V = np.linalg.eigh(A)
    return (V * proj_simplex(w)) @ V.conj().T


def proj_psd(A):
    A = 0.5 * (A + A.conj().T)
    w, V = np.linalg.eigh(A)
    return (V * np.maximum(w, 0.0)) @ V.conj().T


def solve_midpoint_sdp(kraus1, kraus2, max_iter=10000, tol=1e-12, rho_admm=2.0):
    """
    Floating-point primal-dual ADMM solver for Proposition 5 SDP of arXiv:2506.06089:
      min_{X >= 0, Tr(X) = 1, X^{T_{A'B'}} >= 0} Tr(X C^{T_{B'}})
    Returns numerical (dual_lb, primal_ub) in IEEE-754 float64 (no interval-arithmetic certification).
    """
    C = choi_tensor_ABApBp(kraus1, kraus2)
    M = partial_transpose_Bp(C)
    M = 0.5 * (M + M.conj().T)

    X = np.eye(16, dtype=complex) / 16.0
    Y = X.copy()
    U = np.zeros((16, 16), dtype=complex)
    rho = rho_admm
    best_dual = -1e9

    for it in range(max_iter):
        X = proj_spectraplex(Y - U - M / rho)
        Y_prev = Y
        Y = partial_transpose_ApBp(proj_psd(partial_transpose_ApBp(X + U)))
        U = U + (X - Y)

        if (it + 1) % 100 == 0:
            r_norm = np.linalg.norm(X - Y)
            s_norm = rho * np.linalg.norm(Y - Y_prev)
            R_cand = proj_psd(partial_transpose_ApBp(-rho * U))
            S_mat = M - partial_transpose_ApBp(R_cand)
            S_mat = 0.5 * (S_mat + S_mat.conj().T)
            dual_lb = float(np.linalg.eigvalsh(S_mat)[0])
            if dual_lb > best_dual:
                best_dual = dual_lb
            p_val = float(np.real(np.trace(M @ X)))
            if r_norm < tol and s_norm < tol and (p_val - best_dual) < 1e-10:
                break
            if r_norm > 10 * s_norm:
                rho *= 2.0
                U /= 2.0
            elif s_norm > 10 * r_norm:
                rho /= 2.0
                U *= 2.0

    X = proj_spectraplex(X)
    lam_pt = float(np.linalg.eigvalsh(partial_transpose_ApBp(X))[0])
    if lam_pt < 0:
        eps = (-lam_pt) / (1.0 / 16.0 - lam_pt) + 1e-12
        X_feas = (1.0 - eps) * X + eps * np.eye(16, dtype=complex) / 16.0
    else:
        X_feas = X
    primal_ub = float(np.real(np.trace(M @ X_feas)))
    return best_dual, primal_ub


# =====================================================================
# TEST 1: Universal Transposition-Simulation Lemma (Case A: Rank 4)
# =====================================================================
def so3_to_su2(O):
    tr = np.trace(O)
    if tr > 3.0 - 1e-12:
        return I2.copy()
    w_q = 0.5 * np.sqrt(max(0.0, 1.0 + tr))
    if w_q > 1e-6:
        x = (O[2, 1] - O[1, 2]) / (4 * w_q)
        y = (O[0, 2] - O[2, 0]) / (4 * w_q)
        z = (O[1, 0] - O[0, 1]) / (4 * w_q)
    else:
        _, vecs = np.linalg.eigh(O + O.T)
        x, y, z = vecs[:, -1]
    return w_q * I2 - 1j * (x * SX + y * SY + z * SZ)


def bell_diagonalize_rank4(C1, max_iter=300):
    LA = I2.copy()
    LB = I2.copy()
    C = C1.copy()
    for _ in range(max_iter):
        rhoA = np.trace(C.reshape(2, 2, 2, 2), axis1=1, axis2=3)
        rhoA = 0.5 * (rhoA + rhoA.conj().T)
        wA, VA = np.linalg.eigh(rhoA)
        invA = (VA * (1.0 / np.sqrt(wA))) @ VA.conj().T
        invA /= np.sqrt(np.linalg.det(invA))
        LA = invA @ LA
        C = np.kron(invA, I2) @ C @ np.kron(invA, I2).conj().T

        rhoB = np.trace(C.reshape(2, 2, 2, 2), axis1=0, axis2=2)
        rhoB = 0.5 * (rhoB + rhoB.conj().T)
        wB, VB = np.linalg.eigh(rhoB)
        invB = (VB * (1.0 / np.sqrt(wB))) @ VB.conj().T
        invB /= np.sqrt(np.linalg.det(invB))
        LB = invB @ LB
        C = np.kron(I2, invB) @ C @ np.kron(I2, invB).conj().T

        if max(np.linalg.norm(rhoA / np.trace(rhoA) - 0.5 * I2),
               np.linalg.norm(rhoB / np.trace(rhoB) - 0.5 * I2)) < 1e-13:
            break

    paulis = [SX, SY, SZ]
    trC = np.real(np.trace(C))
    T = np.array([[np.real(np.trace(C @ np.kron(paulis[i], paulis[j]))) / trC
                   for j in range(3)] for i in range(3)])
    RA, _, Vt = np.linalg.svd(T)
    RB = Vt.T
    if np.linalg.det(RA) < 0:
        RA[:, -1] *= -1
    if np.linalg.det(RB) < 0:
        RB[:, -1] *= -1
    UA, UB = so3_to_su2(RA.T), so3_to_su2(RB.T)
    B_mat = (UA @ LA).T
    A_mat = UB @ LB
    return A_mat, B_mat


def test_lemma1_caseA():
    rng = np.random.default_rng(42)
    max_err = 0.0
    for _ in range(100):
        bias = rng.choice([0.0, 1.0, 5.0, 15.0])
        Z = rng.normal(size=(8, 2)) + 1j * rng.normal(size=(8, 2))
        if bias > 0:
            Z[0::2, :] *= (1.0 + bias)
        Q, _ = np.linalg.qr(Z)
        K = [Q[2 * i:2 * i + 2, :] for i in range(4)]
        C1 = unnormalized_choi_single(K)
        A, B = bell_diagonalize_rank4(C1)
        M = np.linalg.inv(B.T) @ A
        N = B @ np.linalg.inv(A.T)
        S_T = superop_single([k.T for k in K])
        S_sim = superop_single([M @ k @ N for k in K])
        max_err = max(max_err, float(np.linalg.norm(S_T - S_sim)))
    assert max_err < 1e-10, f"Case A error too large: {max_err}"
    print(f"[PASS] Theorem 1 / Lemma 1 (Case A, 100 random rank-4 non-unital channels): max err = {max_err:.3e}")


def test_lemma1_caseB():
    rng = np.random.default_rng(2026)
    max_err = 0.0
    for _ in range(20):
        G = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        H = G @ G.conj().T + 0.2 * np.eye(3)
        C1p = np.zeros((4, 4), dtype=complex)
        idx = [0, 2, 3]
        for a in range(3):
            for b in range(3):
                C1p[idx[a], idx[b]] = H[a, b]
        A2 = np.array([[H[0, 0], H[0, 2]], [H[2, 0], H[2, 2]]], dtype=complex)
        sol = np.linalg.solve(A2, -np.array([H[0, 1], H[2, 1]], dtype=complex))
        x, y = np.conj(sol[0]), np.conj(sol[1])
        LA1 = np.array([[1, 0], [x, 1]], dtype=complex)
        LB1 = np.array([[1, y], [0, 1]], dtype=complex)
        Chat = np.kron(LA1, LB1) @ C1p @ np.kron(LA1, LB1).conj().T
        theta = np.angle(Chat[0, 3])
        Uph = np.diag([np.exp(-1j * theta / 2), np.exp(1j * theta / 2)])
        Chat = np.kron(Uph, I2) @ Chat @ np.kron(Uph, I2).conj().T
        p, q = Chat[0, 0].real, Chat[3, 3].real
        alpha = (p / q) ** 0.25
        X = np.array([[0, alpha], [1.0 / alpha, 0]], dtype=complex)
        B_mat = (Uph @ LA1).T
        A_mat = LB1
        M = np.linalg.inv(B_mat.T) @ X @ A_mat
        N = B_mat @ X.T @ np.linalg.inv(A_mat.T)
        err = float(np.linalg.norm(SWAP @ C1p @ SWAP - np.kron(N.T, M) @ C1p @ np.kron(N.T, M).conj().T))
        max_err = max(max_err, err)
    assert max_err < 1e-12, f"Case B error too large: {max_err}"
    print(f"[PASS] Theorem 1 / Lemma 1 (Case B, 20 synthetic rank-3 product-kernel PSD matrices): max err = {max_err:.3e}")


# =====================================================================
# TEST 2: Exact Rational Flagship Witness Lambda_{1/4, 1/2} & 21-Term SOS
# =====================================================================
def t1t2_kraus(g, eta):
    return [
        np.array([[1.0, 0.0], [0.0, eta]], dtype=complex),
        np.array([[0.0, np.sqrt(g)], [0.0, 0.0]], dtype=complex),
        np.array([[0.0, 0.0], [0.0, np.sqrt(1.0 - g - eta ** 2)]], dtype=complex),
    ]


def test_flagship_rational_disproof():
    K = t1t2_kraus(0.25, 0.5)
    # 1. CPTP check
    assert np.allclose(sum(k.conj().T @ k for k in K), I2, atol=1e-15)

    # 2. Exact rational endpoint witness: |psi_end> = sqrt(11/15)|00> + sqrt(4/15)|11>
    c = Fraction(11, 15)
    omc = Fraction(4, 15)
    a = Fraction(7, 16) * omc
    disc = a ** 2 + c * omc / 4
    assert disc == Fraction(1, 16)
    lam_end_exact = (a - Fraction(1, 4)) / 2
    assert lam_end_exact == Fraction(-1, 15)

    psi_end = np.array([np.sqrt(11.0 / 15.0), 0, 0, np.sqrt(4.0 / 15.0)], dtype=complex)
    rho_in = np.outer(psi_end, psi_end.conj())
    rho_end = sum(np.kron(I2, k2 @ k1) @ rho_in @ np.kron(I2, k2 @ k1).conj().T for k1 in K for k2 in K)
    neg_end = -min_eig_pt(rho_end)
    assert abs(neg_end - 1.0 / 15.0) < 1e-15

    # 3. Exact 16x16 integer dual-SDP identity: 32*M + 2*I == Q32 + R32^{T_{A'B'}}
    C = choi_tensor_ABApBp(K, K)
    M32 = np.round(32 * np.real(partial_transpose_Bp(C))).astype(int)

    Q_terms = [
        (14, [(0, 1), (10, 1)]), (4, [(0, 1)]),
        (1, [(1, 1), (4, 2), (11, 1), (14, 2)]), (1, [(1, 1), (14, 2)]),
        (1, [(4, 2), (11, 1)]), (2, [(4, 1)]),
        (1, [(3, 1), (6, -1)]), (1, [(6, 1)]),
        (10, [(5, 1), (15, 1)]), (2, [(5, 1)]),
        (1, [(9, 1)]), (4, [(12, 1)]),
    ]
    R_terms = [
        (14, [(0, 1), (5, 1)]), (2, [(0, 1)]),
        (1, [(2, 1), (7, 1), (8, 2), (13, 2)]), (1, [(2, 1), (13, 2)]),
        (1, [(7, 1), (8, 2)]), (2, [(8, 1)]),
        (1, [(3, 1), (9, -1)]),
        (10, [(10, 1), (15, 1)]), (2, [(10, 1)]),
    ]

    def build_mat(terms):
        A = np.zeros((16, 16), dtype=int)
        for wt, entries in terms:
            v = np.zeros(16, dtype=int)
            for idx, val in entries:
                v[idx] += val
            A += wt * np.outer(v, v)
        return A

    Q32 = build_mat(Q_terms)
    R32 = build_mat(R_terms)
    R32_pt = R32.reshape(4, 4, 4, 4).transpose(0, 3, 2, 1).reshape(16, 16)
    assert np.array_equal(M32 + 2 * np.eye(16, dtype=int), Q32 + R32_pt)
    assert np.linalg.eigvalsh(Q32)[0] >= -1e-14
    assert np.linalg.eigvalsh(R32)[0] >= -1e-14

    # 4. Verify 21-term complex SOS identity on 50 random complex pairs (psi, phi) in C^4 x C^4
    rng = np.random.default_rng(12345)
    max_sos_err = 0.0
    for _ in range(50):
        psi = rng.normal(size=4) + 1j * rng.normal(size=4)
        phi = rng.normal(size=4) + 1j * rng.normal(size=4)
        rho = np.outer(psi, psi.conj())
        out_mid = sum(np.kron(k1, k2) @ rho @ np.kron(k1, k2).conj().T for k1 in K for k2 in K)
        lhs = 32.0 * np.real(phi.conj() @ partial_transpose_B(out_mid) @ phi) + 2.0 * (np.linalg.norm(psi) ** 2) * (np.linalg.norm(phi) ** 2)
        w = np.kron(psi.conj(), phi)
        wp = np.kron(psi.conj(), phi.conj())
        rhs = float(np.real(w.conj() @ Q32 @ w + wp.conj() @ R32 @ wp))
        max_sos_err = max(max_sos_err, abs(lhs - rhs))
    assert max_sos_err < 1e-11

    # 5. Check midpoint tightness at |psi_mid> = sqrt(4/5)|00> + sqrt(1/5)|11>
    psi_mid = np.array([np.sqrt(0.8), 0, 0, np.sqrt(0.2)], dtype=complex)
    rho_mid = sum(np.kron(k1, k2) @ np.outer(psi_mid, psi_mid.conj()) @ np.kron(k1, k2).conj().T for k1 in K for k2 in K)
    neg_mid = -min_eig_pt(rho_mid)
    assert abs(neg_mid - 1.0 / 16.0) < 1e-15

    print(f"[PASS] Theorem 2 Flagship Rational Witness Lambda_{{1/4,1/2}}:")
    print(f"       N_end  = 1/15 = {neg_end:.10f}  >  N_mid = 1/16 = {neg_mid:.10f} (exact integer dual-SDP certified)")
    print(f"       21-term complex SOS max err over 50 random C^4xC^4 pairs = {max_sos_err:.3e}")


# =====================================================================
# TEST 3: Asymptotic 2x Family Lambda_{gamma, eta} & Depol-AD Counterexamples
# =====================================================================
def test_asymptotic_and_depol_ad():
    print("\n[INFO] Numerical Floating-Point Primal-Dual ADMM SDP Evidence (identical T1/T2 channels Lambda_{gamma, eta}, aligned endpoint):")
    for g, eta in [(0.25, 0.5), (0.20, 0.10), (0.10, 0.05), (0.05, 0.02)]:
        K = t1t2_kraus(g, eta)
        dual_lb, primal_ub = solve_midpoint_sdp(K, K, max_iter=15000, tol=1e-14)
        g2 = 2 * g - g ** 2
        n_end = (eta ** 4) / (g2 + 2 * eta ** 2)
        n_mid_ub = -dual_lb
        ratio = n_end / n_mid_ub
        asymp = 4 * (1 - g) / (2 - g)
        assert n_end > n_mid_ub, f"Expected N_end_aligned > SDP_UB_num at ({g}, {eta})"
        print(f"       (g={g:.2f}, eta={eta:.2f}): N_end_aligned={n_end:.10f} > SDP_UB_num={n_mid_ub:.10f} | ratio={ratio:.4f}x (aligned asymp {asymp:.4f}x)")

    print("\n[INFO] Numerical Floating-Point Primal-Dual ADMM SDP Evidence (Section III.1 Depol(p) vs AD(gamma), aligned-state grid):")
    for p, g in [(0.20, 0.90), (0.25, 0.98)]:
        K_dep = [np.sqrt(1 - 0.75 * p) * I2, np.sqrt(0.25 * p) * SX, np.sqrt(0.25 * p) * SY, np.sqrt(0.25 * p) * SZ]
        K_ad = [np.array([[1.0, 0.0], [0.0, np.sqrt(1.0 - g)]], dtype=complex),
                np.array([[0.0, np.sqrt(g)], [0.0, 0.0]], dtype=complex)]
        dual_lb, _ = solve_midpoint_sdp(K_dep, K_ad, max_iter=10000, tol=1e-13)
        # Grid search over aligned family sqrt(c)|00> + sqrt(1-c)|11> for id otimes (AD o Depol)
        best_e = 1.0
        for c in np.linspace(0.5, 0.999, 5000):
            psi = np.array([np.sqrt(c), 0, 0, np.sqrt(1 - c)], dtype=complex)
            rho = np.outer(psi, psi.conj())
            out = sum(np.kron(I2, k2 @ k1) @ rho @ np.kron(I2, k2 @ k1).conj().T for k1 in K_dep for k2 in K_ad)
            best_e = min(best_e, min_eig_pt(out))
        n_end = -best_e
        n_mid_ub = -dual_lb
        assert n_end > n_mid_ub
        print(f"       (p={p:.2f}, g={g:.2f}): N_end_aligned(ADoDep)={n_end:.8f} > SDP_UB_num(DepxAD)={n_mid_ub:.8f} | ratio={n_end/n_mid_ub:.4f}x")
    print("[PASS] All numerical floating-point SDP checks passed!")


if __name__ == "__main__":
    test_lemma1_caseA()
    test_lemma1_caseB()
    test_flagship_rational_disproof()
    test_asymptotic_and_depol_ad()
    print("\nALL CHECKS PASSED!")
