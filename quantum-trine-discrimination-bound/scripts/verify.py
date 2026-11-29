#!/usr/bin/env python3
"""
Independent exact algebraic and concrete numerical verification of the proof of
Conjecture 6.3 (The Trine Bound) from Mihály Weiner (arXiv:2609.17920v1).

Part 1: Exact Z[sqrt(3)] verification (pure integer arithmetic, zero floating-point)
  - Verifies the exact polynomial identities in Z[sqrt(3)][Z_2 * Z_2 * Z_2]:
      1296 * M_1 = u1E^* A_1 u1E + 6 * u1O^* B_1 u1O
      1296 * S_1 = u2E^* A_2 u2E + 6 * u2O^* B_2 u2O
      1296 * (M_1 + M_2 + M_3) = 1296 * 1
      1296 * (M_1 - S_1) = (864 - 648*sqrt(3))*1 + 648*a + 648*b
  - Verifies the exact fraction-free Bareiss LDL^T SOS decompositions of the
    4x4 even blocks A_1, A_2 and the direct 3-term rank-one SOS decompositions
    of the 3x3 odd blocks B_1, B_2, including exact positivity of all scaling
    factors and weights.

Part 2: Concrete matrix sanity checks (floating-point, complex Hilbert spaces C^d)
  - Evaluates the explicit feasible witness POVM (M_1, M_2, M_3) and its upper
    bound T_w - S_POVM >= B_w (note: T_w - S_POVM is the witness upper bound,
    not the exact SDP optimum B_w / beta), together with POVM and margin
    positivity, on:
      * Qubit trine (matches analytic 3*sqrt(3)/2 - 2 within floating-point tolerance)
      * Orthogonal qutrit triple (true beta = 0)
      * Classical vertex M (true beta = 0)
      * Weiner Section 8 four-dimensional triple (unweighted & w = (10, 1, 1))
      * 350 random complex density-matrix triples across d in {2, 3, 4, 5, 6, 7, 8}
        (50 trials per dimension, random rank 1 <= r <= d including rank-1 pure
        states; tested both unweighted and with random nonnegative priors).
"""

import math
import numpy as np


# =============================================================================
# Part 1: Exact Z[sqrt(3)] arithmetic and free-product algebra Z_2 * Z_2 * Z_2
# =============================================================================

class Z3:
    __slots__ = ("a", "b")

    def __init__(self, a: int, b: int = 0):
        self.a = int(a)
        self.b = int(b)

    def __add__(self, o: "Z3") -> "Z3":
        return Z3(self.a + o.a, self.b + o.b)

    def __sub__(self, o: "Z3") -> "Z3":
        return Z3(self.a - o.a, self.b - o.b)

    def __neg__(self) -> "Z3":
        return Z3(-self.a, -self.b)

    def __mul__(self, o: "Z3") -> "Z3":
        return Z3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, Z3) and self.a == o.a and self.b == o.b

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def is_pos(self) -> bool:
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return a > 0 or b > 0
        if a <= 0 and b <= 0:
            return False
        if a > 0:
            return a * a > 3 * b * b
        return 3 * b * b > a * a

    def to_float(self) -> float:
        return self.a + self.b * math.sqrt(3.0)

    def __repr__(self) -> str:
        return f"({self.a} + {self.b}*√3)"


ZERO = Z3(0, 0)
ONE = Z3(1, 0)
S3 = Z3(0, 1)


def reduce_word(w: str) -> str:
    st = []
    for ch in w:
        if st and st[-1] == ch:
            st.pop()
        else:
            st.append(ch)
    return "".join(st)


def adj_word(w: str) -> str:
    return w[::-1]


def sigma_word(w: str):
    sign = 1
    out = []
    for ch in w:
        if ch == "a":
            out.append("c")
        elif ch == "b":
            out.append("a")
            sign = -sign
        elif ch == "c":
            out.append("b")
            sign = -sign
        else:
            raise ValueError(ch)
    return sign, reduce_word("".join(out))


def poly_add(p: dict, q: dict) -> dict:
    res = dict(p)
    for w, c in q.items():
        nv = res.get(w, ZERO) + c
        if nv.is_zero():
            res.pop(w, None)
        else:
            res[w] = nv
    return res


def poly_smul(s: Z3, p: dict) -> dict:
    if s.is_zero():
        return {}
    return {w: s * c for w, c in p.items() if not (s * c).is_zero()}


def poly_star(p: dict) -> dict:
    return {adj_word(w): c for w, c in p.items()}


def poly_mul(p: dict, q: dict) -> dict:
    res = {}
    for w1, c1 in p.items():
        for w2, c2 in q.items():
            w = reduce_word(w1 + w2)
            nv = res.get(w, ZERO) + c1 * c2
            if nv.is_zero():
                res.pop(w, None)
            else:
                res[w] = nv
    return res


def poly_sigma(p: dict) -> dict:
    res = {}
    for w, c in p.items():
        s, w2 = sigma_word(w)
        nv = res.get(w2, ZERO) + Z3(s) * c
        if nv.is_zero():
            res.pop(w2, None)
        else:
            res[w2] = nv
    return res


def quad_poly(G, basis):
    res = {}
    k = len(G)
    for i in range(k):
        ui_star = poly_star(basis[i])
        for j in range(k):
            if not G[i][j].is_zero():
                res = poly_add(res, poly_smul(G[i][j], poly_mul(ui_star, basis[j])))
    return res


# Basis polynomials
u1E = [
    {"": S3, "a": ONE, "b": ONE},
    {"": ONE, "ab": Z3(-1), "ba": Z3(-1)},
    {"": Z3(2), "ac": ONE, "bc": Z3(-1), "ca": ONE, "cb": Z3(-1)},
    {"ac": ONE, "bc": Z3(-1), "ca": Z3(-1), "cb": ONE},
]
u1O = [
    {"a": ONE, "b": Z3(-1), "c": ONE},
    {"a": S3, "b": -S3, "ab": ONE, "ba": Z3(-1)},
    {"ac": ONE, "bc": ONE, "ca": ONE, "cb": ONE},
]
u2E = [
    {"": -S3, "a": ONE, "b": ONE},
    u1E[1],
    u1E[2],
    u1E[3],
]
u2O = [
    u1O[0],
    {"a": -S3, "b": S3, "ab": ONE, "ba": Z3(-1)},
    u1O[2],
]

# Exact Gram blocks (1296 * A1, 216 * B1, 1296 * A2, 216 * B2)
A1 = [
    [Z3(84, -12), Z3(-90, 40), Z3(-27, 16), Z3(63, -36)],
    [Z3(-90, 40), Z3(-48, 36), Z3(3, 0), Z3(-6, 6)],
    [Z3(-27, 16), Z3(3, 0), Z3(-24, 15), Z3(48, -27)],
    [Z3(63, -36), Z3(-6, 6), Z3(48, -27), Z3(-30, 21)],
]
B1 = [
    [Z3(4, -2), ZERO, ZERO],
    [ZERO, Z3(-2, 2), Z3(-4, 2)],
    [ZERO, Z3(-4, 2), Z3(2, -1)],
]
A2 = [
    [Z3(-78, 96), Z3(-18, 34), Z3(-27, 16), Z3(-9, 12)],
    [Z3(-18, 34), Z3(-30, 36), Z3(3, 0), Z3(-6, 6)],
    [Z3(-27, 16), Z3(3, 0), Z3(24, -12), ZERO],
    [Z3(-9, 12), Z3(-6, 6), ZERO, Z3(18, -6)],
]
B2 = [
    [Z3(4, -2), ZERO, ZERO],
    [ZERO, Z3(1, 2), Z3(-4, 2)],
    [ZERO, Z3(-4, 2), Z3(2, -1)],
]

# Exact Bareiss fraction-free SOS certificates for 4x4 even blocks A1, A2
scaleA1 = Z3(-1064829798820572975936, 614779770993854907456)
coeffsA1 = [
    Z3(-10162082026743561792, 5867080793725382928),
    Z3(275140551017664, -158852471073876),
    Z3(12941927604, -7471998252),
    Z3(-1919952, 1125936),
]
rowsA1 = [
    [Z3(84, -12), Z3(-90, 40), Z3(-27, 16), Z3(63, -36)],
    [ZERO, Z3(-18228, 10800), Z3(-4098, 2484), Z3(9270, -5184)],
    [ZERO, ZERO, Z3(1113984, -642996), Z3(-2227446, 1285812)],
    [ZERO, ZERO, ZERO, Z3(123509961, -71308080)],
]

scaleA2 = Z3(-72587369559202680960, 41908340963071944000)
coeffsA2 = [
    Z3(297152076226438080, -171560790324793440),
    Z3(17849277579600, -10305250696440),
    Z3(-4153802310, 2399159736),
    Z3(-1981080, 1204128),
]
rowsA2 = [
    [Z3(-78, 96), Z3(-18, 34), Z3(-27, 16), Z3(-9, 12)],
    [ZERO, Z3(8916, -4464), Z3(-2352, 1494), Z3(810, -522)],
    [ZERO, ZERO, Z3(526320, -302040), Z3(38268, -22014)],
    [ZERO, ZERO, ZERO, Z3(17017317, -9814068)],
]

# Direct 3-term rank-one SOS certificates for 3x3 odd blocks B1, B2 (scale = 1)
coeffsB1 = [Z3(4, -2), Z3(2, -1), Z3(-10, 6)]
coeffsB2 = [Z3(4, -2), Z3(2, -1), Z3(-7, 6)]
rowsB = [
    [ONE, ZERO, ZERO],
    [ZERO, Z3(-2), ONE],
    [ZERO, ONE, ZERO],
]


def verify_exact_algebraic():
    print("=== Part 1: Exact Z[sqrt(3)] Algebraic Verification ===")
    # 1. Positivity and exact SOS identities for all 4 Gram blocks
    for name, M, sc, coeffs, rows in [
        ("A1", A1, scaleA1, coeffsA1, rowsA1),
        ("A2", A2, scaleA2, coeffsA2, rowsA2),
        ("B1", B1, ONE, coeffsB1, rowsB),
        ("B2", B2, ONE, coeffsB2, rowsB),
    ]:
        assert sc.is_pos(), f"{name}: scale not positive"
        for r, c in enumerate(coeffs):
            assert c.is_pos(), f"{name}: coeff[{r}] not positive"
        k = len(M)
        for i in range(k):
            for j in range(k):
                lhs = sc * M[i][j]
                rhs = ZERO
                for r in range(k):
                    rhs = rhs + coeffs[r] * rows[r][i] * rows[r][j]
                assert lhs == rhs, f"{name} SOS mismatch at ({i},{j})"
    print("  [PASS] Even 4x4 blocks (A1, A2) verified strictly PD via exact Bareiss Z[sqrt(3)] SOS.")
    print("  [PASS] Odd 3x3 blocks (B1, B2) verified strictly PD via direct 3-term Z[sqrt(3)] SOS.")

    # 2. Exact polynomial identities in Z[sqrt(3)][Z_2 * Z_2 * Z_2]
    E1 = poly_add(quad_poly(A1, u1E), poly_smul(Z3(6), quad_poly(B1, u1O)))
    S1 = poly_add(quad_poly(A2, u2E), poly_smul(Z3(6), quad_poly(B2, u2O)))
    E2 = poly_sigma(E1)
    E3 = poly_sigma(E2)
    S2 = poly_sigma(S1)
    S3_poly = poly_sigma(S2)

    # Check Hermiticity
    for w, c in E1.items():
        assert c == E1.get(adj_word(w), ZERO), f"E1 not self-adjoint at {w}"
    for w, c in S1.items():
        assert c == S1.get(adj_word(w), ZERO), f"S1 not self-adjoint at {w}"

    # Check E1 + E2 + E3 == 1296 * 1
    E_sum = poly_add(E1, poly_add(E2, E3))
    assert E_sum == {"": Z3(1296)}, f"Partition of unity failed: {E_sum}"
    print("  [PASS] Exact partition of unity: 1296*(M1 + M2 + M3) == 1296*1 (all 46 reduced words).")

    # Check E1 - S1 == (864 - 648*sqrt(3))*1 + 648*a + 648*b
    margin = poly_add(E1, poly_smul(Z3(-1), S1))
    expected_margin = {"": Z3(864, -648), "a": Z3(648), "b": Z3(648)}
    assert margin == expected_margin, f"Margin identity failed: {margin}"
    print("  [PASS] Exact margin identity: 1296*(M1 - S1) == (864 - 648*sqrt(3))*1 + 648*(a + b).")
    print(f"  [INFO] M1 has {len(E1)} nonzero words in Z_2 * Z_2 * Z_2.")
    return (E1, E2, E3), (S1, S2, S3_poly)


# =============================================================================
# Part 2: Concrete Complex Matrix Sanity Checks (Floating-Point Witness Bounds)
# =============================================================================

def helstrom_involution(D: np.ndarray) -> np.ndarray:
    w, Q = np.linalg.eigh(0.5 * (D + D.conj().T))
    s = np.where(w >= 0.0, 1.0, -1.0)
    return (Q * s) @ Q.conj().T


def eval_word_mat(w: str, A: np.ndarray, B: np.ndarray, C: np.ndarray) -> np.ndarray:
    d = A.shape[0]
    res = np.eye(d, dtype=A.dtype)
    for ch in w:
        if ch == "a":
            res = res @ A
        elif ch == "b":
            res = res @ B
        elif ch == "c":
            res = res @ C
    return res


def eval_polys(polys, A, B, C):
    d = A.shape[0]
    out = []
    for poly in polys:
        M = np.zeros((d, d), dtype=A.dtype)
        for w, c in poly.items():
            M += (c.to_float() / 1296.0) * eval_word_mat(w, A, B, C)
        out.append(M)
    return out


def check_triple(name, rhos, weights, E_polys, S_polys):
    d = rhos[0].shape[0]
    w_rhos = [weights[i] * rhos[i] for i in range(3)]
    A = helstrom_involution(w_rhos[0] - w_rhos[1])
    B = helstrom_involution(w_rhos[0] - w_rhos[2])
    C = helstrom_involution(w_rhos[1] - w_rhos[2])
    M1, M2, M3 = eval_polys(E_polys, A, B, C)
    R1, R2, R3 = eval_polys(S_polys, A, B, C)

    sum_err = np.linalg.norm(M1 + M2 + M3 - np.eye(d))
    min_povm_eig = min(np.min(np.linalg.eigvalsh(0.5 * (M + M.conj().T))) for M in (M1, M2, M3))
    min_margin_eig = min(np.min(np.linalg.eigvalsh(0.5 * (R + R.conj().T))) for R in (R1, R2, R3))

    T_w = 0.5 * (
        np.real(np.trace(A @ (w_rhos[0] - w_rhos[1])))
        + np.real(np.trace(B @ (w_rhos[0] - w_rhos[2])))
        + np.real(np.trace(C @ (w_rhos[1] - w_rhos[2])))
    )
    S_povm = sum(np.real(np.trace(w_rhos[i] @ M)) for i, M in enumerate((M1, M2, M3)))
    witness_ub = T_w - S_povm  # Feasible witness upper bound >= true B_w (or beta)
    bound = (math.sqrt(3.0) / 2.0 - 2.0 / 3.0) * sum(weights)

    assert sum_err < 1e-12, f"{name}: POVM sum err {sum_err}"
    assert min_povm_eig > -1e-12, f"{name}: negative POVM eigenvalue {min_povm_eig}"
    assert min_margin_eig > -1e-12, f"{name}: negative margin eigenvalue {min_margin_eig}"
    assert witness_ub <= bound + 1e-12, f"{name}: bound violated: {witness_ub} > {bound}"
    return witness_ub, bound, sum_err, min_povm_eig, min_margin_eig


def verify_concrete_matrices(E_polys, S_polys):
    print("\n=== Part 2: Concrete Matrix Sanity Checks (Floating-Point Witness Upper Bounds) ===")
    print("  Note: T_w - S_POVM is the feasible witness upper bound (>= true B_w / beta),")
    print("        not the exact SDP optimum.")
    btr = 1.5 * math.sqrt(3.0) - 2.0

    # 1. Qubit trine
    I2 = np.eye(2, dtype=complex)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    s3 = math.sqrt(3.0)
    trine = [
        0.5 * (I2 + sx),
        0.5 * (I2 - 0.5 * sx + 0.5 * s3 * sy),
        0.5 * (I2 - 0.5 * sx - 0.5 * s3 * sy),
    ]
    b, bnd, _, _, _ = check_triple("Qubit trine", trine, [1.0, 1.0, 1.0], E_polys, S_polys)
    assert abs(b - btr) < 1e-13
    print(
        f"  [PASS] Qubit trine: witness upper bound T - S_POVM = {b:.15f} "
        f"(matches analytic 3*sqrt(3)/2 - 2 = {btr:.15f} within floating-point tolerance)"
    )

    # 2. Orthogonal qutrit triple (true beta = 0)
    orth = [np.diag([1.0, 0.0, 0.0]), np.diag([0.0, 1.0, 0.0]), np.diag([0.0, 0.0, 1.0])]
    b, bnd, _, _, _ = check_triple("Orthogonal qutrits", orth, [1.0, 1.0, 1.0], E_polys, S_polys)
    print(f"  [PASS] Orthogonal qutrits (true beta = 0): witness T - S_POVM = {b:.12f} <= {bnd:.12f}")

    # 3. Classical vertex M = (1/2, 1/2, 1/2, 3/2) (true beta = 0)
    cls_M = [np.diag([0.5, 0.5, 0.0]), np.diag([0.5, 0.0, 0.5]), np.diag([0.0, 0.5, 0.5])]
    b, bnd, _, _, _ = check_triple("Classical vertex M", cls_M, [1.0, 1.0, 1.0], E_polys, S_polys)
    print(f"  [PASS] Classical vertex M (true beta = 0): witness T - S_POVM = {b:.12f} <= {bnd:.12f}")

    # 4. Weiner Section 8 four-dimensional example (unweighted & weighted)
    sec8 = []
    for idx, (c_w, f_w, t_w) in enumerate([(0.1, 0.81, 0.09), (0.1, 0.0, 0.9), (0.1, 0.0, 0.9)]):
        R = np.zeros((4, 4), dtype=complex)
        R[0, 0] = c_w
        R[1, 1] = f_w
        R[2:, 2:] = t_w * trine[idx]
        sec8.append(R)
    b1, bnd1, _, _, _ = check_triple("Weiner Sec.8 unweighted", sec8, [1.0, 1.0, 1.0], E_polys, S_polys)
    b2, bnd2, _, _, _ = check_triple("Weiner Sec.8 w=(10,1,1)", sec8, [10.0, 1.0, 1.0], E_polys, S_polys)
    print(f"  [PASS] Weiner Sec.8 (unweighted):  witness T - S_POVM   = {b1:.12f} <= {bnd1:.12f}")
    print(f"  [PASS] Weiner Sec.8 (w=(10,1,1)):  witness T_w - S_POVM = {b2:.12f} <= {bnd2:.12f}")

    # 5. 350 random complex density-matrix triples across d in {2, 3, 4, 5, 6, 7, 8}
    #    (50 trials per dimension, random rank 1 <= r <= d including rank-1 pure states)
    dims = [2, 3, 4, 5, 6, 7, 8]
    trials_per_dim = 50
    rng = np.random.default_rng(20260915)
    max_gap_unw = -1e9
    max_gap_w = -1e9
    worst_sum_err = 0.0
    worst_min_povm_eig = 1e9
    worst_min_margin_eig = 1e9
    for d in dims:
        for _ in range(trials_per_dim):
            rhos = []
            for _ in range(3):
                rk = int(rng.integers(1, d + 1))
                Zmat = rng.standard_normal((d, rk)) + 1j * rng.standard_normal((d, rk))
                R = Zmat @ Zmat.conj().T
                rhos.append(R / np.real(np.trace(R)))
            b, bnd, se, me, mme = check_triple(f"rand_d{d}", rhos, [1.0, 1.0, 1.0], E_polys, S_polys)
            max_gap_unw = max(max_gap_unw, b - bnd)
            worst_sum_err = max(worst_sum_err, se)
            worst_min_povm_eig = min(worst_min_povm_eig, me)
            worst_min_margin_eig = min(worst_min_margin_eig, mme)

            ws = rng.uniform(0.05, 5.0, size=3).tolist()
            bw, bndw, sew, mew, mmew = check_triple(f"rand_w_d{d}", rhos, ws, E_polys, S_polys)
            max_gap_w = max(max_gap_w, bw - bndw)
            worst_sum_err = max(worst_sum_err, sew)
            worst_min_povm_eig = min(worst_min_povm_eig, mew)
            worst_min_margin_eig = min(worst_min_margin_eig, mmew)

    total_trials = len(dims) * trials_per_dim
    print(
        f"  [PASS] {total_trials} random complex density-matrix triples across d in {dims} "
        f"({trials_per_dim}/dim, ranks 1..d incl. rank-1, unweighted & weighted):"
    )
    print(f"         max ||M1+M2+M3 - I||              = {worst_sum_err:.3e}")
    print(f"         min eigenvalue of M_1, M_2, M_3   = {worst_min_povm_eig:+.6e}")
    print(f"         min eigenvalue of S_1, S_2, S_3   = {worst_min_margin_eig:+.6e}")
    print(f"         max (witness_unw - btr)           = {max_gap_unw:+.6e} <= 0")
    print(f"         max (witness_w - bound_w)         = {max_gap_w:+.6e} <= 0")


if __name__ == "__main__":
    E_polys, S_polys = verify_exact_algebraic()
    verify_concrete_matrices(E_polys, S_polys)
    print("\nALL VERIFICATIONS PASSED SUCCESSFULLY.")
