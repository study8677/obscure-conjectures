#!/usr/bin/env python3
"""
Reproducible numerical cross-checks (deterministic seed 20261129) for:
1. Rank-one Conjecture 2 (Wu, arXiv:2611.24604v1) in arbitrary dimension C^d:
   - Exact 5x5 cyclic Cholesky SOS identity (500 random trials)
   - All 4 quadrilateral vertex inequalities V0, V1, V2, V3 >= 0 (50,000 samples + boundary cases)
   - Explicit 3D KCBS pentagon sharpness witness and 50,000 random complex rank-one pentagons
2. Higher-rank Conjecture 2 finite-sample sanity check (d = 5, 6, 7) and verification of
   the naive rank-one compression obstruction T(Q_i, Q_{i+2}) > T(P_i, P_{i+2})
3. Open Problem Eq. (20) (Hilbert-Schmidt Grothendieck inequality): finite sampled
   floating-point LP sanity check for (4,4) and (5,5) with r = 2, 3 (NOT a global certificate)
"""

import itertools
import numpy as np
from scipy.optimize import linprog


def verify_cholesky5(rng):
    max_err = 0.0
    for _ in range(500):
        a1, a2, a3, a4, a5 = rng.uniform(0.1, 0.9, 5)
        lam = rng.uniform(1.1, 2.5)
        r1, r2, r3, r4, r5 = rng.normal(size=5)
        x1, x2, x3, x4, x5 = a1**2, a2**2, a3**2, a4**2, a5**2
        S1 = x1 + x2 + x3 + x4 + x5
        S2 = x1 * x3 + x2 * x4 + x3 * x5 + x4 * x1 + x5 * x2
        D1 = lam
        D2 = lam**2 - x1
        D3 = lam * (lam**2 - x1 - x2)
        D4 = lam**4 - (x1 + x2 + x3) * lam**2 + x1 * x3
        D5 = lam**5 - S1 * lam**3 + S2 * lam - 2 * a1 * a2 * a3 * a4 * a5
        L1 = D1 * r1 - a1 * r2 - a5 * r5
        L2 = D2 * r2 - a2 * D1 * r3 - a1 * a5 * r5
        L3 = D3 * r3 - a3 * D2 * r4 - a1 * a2 * a5 * r5
        L4 = D4 * r4 - (a4 * D3 + a1 * a2 * a3 * a5) * r5
        Q = lam * (r1**2 + r2**2 + r3**2 + r4**2 + r5**2) - 2 * (
            a1 * r1 * r2 + a2 * r2 * r3 + a3 * r3 * r4 + a4 * r4 * r5 + a5 * r5 * r1
        )
        SOS = (
            L1**2 / D1
            + L2**2 / (D1 * D2)
            + L3**2 / (D2 * D3)
            + L4**2 / (D3 * D4)
            + (D5 / D4) * r5**2
        )
        max_err = max(max_err, abs(Q - SOS))
    print(f"[1] 5x5 Cholesky SOS identity max error (500 tests): {max_err:.2e}")
    assert max_err < 1e-11


def eval_quad_vertices(u, v, x1):
    T = np.sqrt(u * (1.0 - u) * v * (1.0 - v))
    lam = 1.0 + T
    x1_star = (1.0 - u) * (1.0 - v)
    D = 1.0 - x1_star
    x3_star = (1.0 - u) * v / D
    x4_star = (1.0 - v) * u / D
    w = u * np.sqrt(x1 * (1.0 - v) / (1.0 - u))
    wp = v * np.sqrt(x1 * (1.0 - u) / (1.0 - v))
    C = lam**5 - (u + v + x1) * lam**3 + u * v * lam
    A = lam * (lam**2 - v - x1) + w
    B = lam * (lam**2 - u - x1) + wp
    V0 = C
    V1 = C - A * (1.0 - u)
    V2 = C - B * (1.0 - v)
    V3 = C - A * x3_star - B * x4_star
    return V0, V1, V2, V3


def verify_quad_vertices(rng):
    n_samples = 50000
    u = rng.uniform(1e-4, 1.0 - 1e-4, n_samples)
    v = rng.uniform(1e-4, 1.0 - 1e-4, n_samples)
    x1_max = np.minimum(np.minimum(u, v), (1.0 - u) * (1.0 - v))
    # Mix interior samples with exact boundary samples x1 = 0 and x1 = x1_max
    frac = rng.uniform(0.0, 1.0, n_samples)
    frac[:2000] = 0.0
    frac[2000:4000] = 1.0
    x1 = frac * x1_max
    V0, V1, V2, V3 = eval_quad_vertices(u, v, x1)
    mins = [float(np.min(V0)), float(np.min(V1)), float(np.min(V2)), float(np.min(V3))]
    print(
        f"[2] 4 quadrilateral vertices ({n_samples} samples incl. boundaries): "
        f"min(V0, V1, V2, V3) = ({mins[0]:.3e}, {mins[1]:.3e}, {mins[2]:.3e}, {mins[3]:.3e})"
    )
    assert min(mins) >= -1e-12


def verify_rank1_single_index(rng):
    # Explicit 3D KCBS pentagon witness (azimuths 4*pi*j/5, height 5^(-1/4), state e_3)
    s5 = np.sqrt(5.0)
    cz = 5.0 ** (-0.25)
    r = np.sqrt(1.0 - 1.0 / s5)
    vecs = np.array(
        [[r * np.cos(4 * np.pi * j / 5), r * np.sin(4 * np.pi * j / 5), cz] for j in range(5)]
    )
    orth_err = max(abs(np.dot(vecs[j], vecs[(j + 1) % 5])) for j in range(5))
    psi = np.array([0.0, 0.0, 1.0])
    val_minus_2 = float(sum(np.dot(vecs[j], psi) ** 2 for j in range(5)) - 2.0)
    z_kcbs = [float(np.dot(vecs[j], vecs[(j + 2) % 5]) ** 2) for j in range(5)]
    T_kcbs = [np.sqrt(z * (1.0 - z)) for z in z_kcbs]
    rhs_kcbs = max(T_kcbs[j] * T_kcbs[(j + 1) % 5] for j in range(5))
    kcbs_err = max(orth_err, abs(val_minus_2 - (s5 - 2.0)), abs(rhs_kcbs - (s5 - 2.0)))
    assert kcbs_err < 1e-14

    max_ratio = 0.0
    max_diff = -1e9
    for _ in range(50000):
        x = rng.uniform(0.0, 1.0, 5)
        a = np.sqrt(x)
        phi = rng.uniform(0, 2 * np.pi)
        G = np.eye(5, dtype=np.complex128)
        for k in range(4):
            G[k, k + 1] = a[k]
            G[k + 1, k] = a[k]
        G[4, 0] = a[4] * np.exp(1j * phi)
        G[0, 4] = a[4] * np.exp(-1j * phi)
        e = np.linalg.eigvalsh(G)
        if e[0] < 0:
            scale = 1.0 / (1.0 - e[0]) * rng.uniform(0.7, 1.0)
            a *= scale
            x = a**2
            G = np.eye(5, dtype=np.complex128)
            for k in range(4):
                G[k, k + 1] = a[k]
                G[k + 1, k] = a[k]
            G[4, 0] = a[4] * np.exp(1j * phi)
            G[0, 4] = a[4] * np.exp(-1j * phi)
            e = np.linalg.eigvalsh(G)
        V = float(e[-1] - 2.0)
        k = int(np.argmin(x))
        # In 5-star order, x_k minimal => opposite crossing pair is x_{k+1}, x_{k+4}
        u_val, v_val = x[(k + 1) % 5], x[(k + 4) % 5]
        T = np.sqrt(max(u_val * (1.0 - u_val) * v_val * (1.0 - v_val), 0.0))
        max_diff = max(max_diff, V - T)
        if V > 1e-6:
            max_ratio = max(max_ratio, V / T)
    print(
        f"[3] Rank-1 KCBS witness err = {kcbs_err:.2e}; "
        f"50,000 complex rank-1 pentagons: max(V - T_{{k+2}}T_{{k+3}}) = {max_diff:+.8f}, max ratio = {max_ratio:.8f}"
    )
    assert max_diff <= 1e-10


def random_subspace_projector(rng, basis_cols, rank):
    """Sample a random orthogonal projector of given rank inside span(basis_cols)."""
    dim = basis_cols.shape[1]
    assert rank <= dim
    Z = rng.normal(size=(dim, rank)) + 1j * rng.normal(size=(dim, rank))
    Q, _ = np.linalg.qr(Z)
    U = basis_cols @ Q[:, :rank]
    return U @ U.conj().T


def orth_complement_basis(P_sum, tol=1e-10):
    vals, vecs = np.linalg.eigh(P_sum)
    return vecs[:, vals < tol]


def sample_higher_rank_pentagon(rng, d, ranks):
    """Construct an exact orthogonal pentagon (P_i P_{i+1} = 0) of given ranks in C^d."""
    r0, r1, r2, r3, r4 = ranks
    I = np.eye(d, dtype=np.complex128)
    P0 = random_subspace_projector(rng, I, r0)
    B0 = orth_complement_basis(P0)
    P4 = random_subspace_projector(rng, B0, r4)
    P1 = random_subspace_projector(rng, B0, r1)
    B4 = orth_complement_basis(P4)
    P3 = random_subspace_projector(rng, B4, r3)
    B13 = orth_complement_basis(P1 + P3)
    assert B13.shape[1] >= r2
    P2 = random_subspace_projector(rng, B13, r2)
    return [P0, P1, P2, P3, P4]


def op_norm_commutator(P, Q):
    return float(np.linalg.norm(P @ Q - Q @ P, ord=2))


def verify_higher_rank_sanity(rng):
    profiles = [
        (5, (2, 1, 2, 1, 1), 120),
        (6, (2, 1, 2, 1, 2), 120),
        (7, (2, 2, 2, 2, 2), 120),
    ]
    total = 0
    max_orth_err = 0.0
    max_diff = -1e9
    max_ratio = 0.0
    obstruction_count = 0
    max_obstruction_ratio = 1.0

    for d, ranks, trials in profiles:
        for _ in range(trials):
            Ps = sample_higher_rank_pentagon(rng, d, ranks)
            total += 1
            for i in range(5):
                max_orth_err = max(max_orth_err, float(np.linalg.norm(Ps[i] @ Ps[(i + 1) % 5], ord=2)))
            S = sum(Ps)
            vals, vecs = np.linalg.eigh(S)
            V = float(vals[-1] - 2.0)
            psi = vecs[:, -1]
            T = [op_norm_commutator(Ps[i], Ps[(i + 2) % 5]) for i in range(5)]
            rhs = max(T[i] * T[(i + 1) % 5] for i in range(5))
            max_diff = max(max_diff, V - rhs)
            if V > 1e-6 and rhs > 1e-12:
                max_ratio = max(max_ratio, V / rhs)

            # Naive rank-one compression Q_i = P_i |psi><psi| P_i / ||P_i psi||^2 (or 0 if P_i psi = 0)
            Qs = []
            for P in Ps:
                v = P @ psi
                nrm = np.linalg.norm(v)
                if nrm <= 1e-12:
                    Qs.append(np.zeros((d, d), dtype=np.complex128))
                else:
                    u = v / nrm
                    Qs.append(np.outer(u, u.conj()))
            for i in range(5):
                if T[i] > 1e-6:
                    Tq = op_norm_commutator(Qs[i], Qs[(i + 2) % 5])
                    ratio_q = Tq / T[i]
                    if ratio_q > 1.0 + 1e-6:
                        obstruction_count += 1
                        max_obstruction_ratio = max(max_obstruction_ratio, ratio_q)

    print(
        f"[4] Higher-rank Conjecture 2 sanity check ({total} exact pentagons across d=5,6,7): "
        f"orth err = {max_orth_err:.2e}, max(V - rhs) = {max_diff:+.8f}, max(V/rhs) = {max_ratio:.8f}; "
        f"compression obstruction T(Q)/T(P) > 1 observed {obstruction_count} times (max ratio {max_obstruction_ratio:.4f})"
    )
    assert max_orth_err < 1e-12
    assert max_diff <= 1e-10
    assert obstruction_count > 0


def verify_eq20_planar_lp(rng):
    # Finite sampled floating-point LP sanity check (NOT a global certificate).
    for (n, m) in [(4, 4), (5, 5)]:
        verts = []
        for s_rest in itertools.product([-1, 1], repeat=n - 1):
            s = np.array((1,) + s_rest, dtype=float)
            for t in itertools.product([-1, 1], repeat=m):
                verts.append(np.outer(s, np.array(t, dtype=float)).ravel())
        V_mat = np.array(verts)
        for r in (2, 3):
            best = 0.0
            n_trials = 30
            solved = 0
            for _ in range(n_trials):
                U = rng.normal(size=(n, r))
                U /= np.linalg.norm(U, axis=1, keepdims=True)
                V = rng.normal(size=(m, r))
                V /= np.linalg.norm(V, axis=1, keepdims=True)
                w = rng.normal(size=r)
                w /= np.linalg.norm(w)
                W = np.diag(w)
                Z = U @ W @ V.T
                res = linprog(
                    -Z.ravel(),
                    A_ub=V_mat,
                    b_ub=np.ones(V_mat.shape[0]),
                    bounds=(None, None),
                    method="highs",
                )
                assert res.success, f"LP failed for ({n}x{m}, r={r}): {res.message}"
                solved += 1
                best = max(best, float(-res.fun))
            assert solved == n_trials
            print(
                f"[5] Eq. (20) sampled LP sanity check ({n}x{m}, r={r}, {solved}/{n_trials} LPs succeeded): "
                f"max <M, UWV^T>/beta_C(M) = {best:.8f}"
            )
            assert best <= 1.0 + 1e-8


if __name__ == "__main__":
    rng = np.random.default_rng(20261129)
    verify_cholesky5(rng)
    verify_quad_vertices(rng)
    verify_rank1_single_index(rng)
    verify_higher_rank_sanity(rng)
    verify_eq20_planar_lp(rng)
    print("All numerical checks passed.")
