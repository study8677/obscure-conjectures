#!/usr/bin/env python3
"""
Verification script for OEIS A132411 (Peter Bala's sparse q-series identity):

    F(q) = sum_{n >= 0} q^{2n} * prod_{k >= 2n+2} (1 - (-q)^k)
         = sum_{m >= 1} q^{m^2 - 1}
         = 1 + q^3 + q^8 + q^15 + q^24 + ...

Checks:
  1. Exact formal power series expansion of F(q) up to q^400.
  2. Selected finite-polynomial specializations used in the Lean 4 proof (M = 1..12);
     the general homogeneous identities and arbitrary-cutoff stabilization are proved in Lean.
  3. Combinatorial check of the signed distinct-part partition identity by DP for 1 <= N <= 60
     and direct enumeration for 1 <= N <= 35.
"""

from math import isqrt


def poly_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return poly_trim(res)


def poly_mul(a, b, cap=None):
    if not a or not b:
        return []
    n = len(a) + len(b) - 1
    if cap is not None:
        n = min(n, cap)
    res = [0] * n
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        if cap is not None and i >= cap:
            break
        limit = len(b) if cap is None else min(len(b), cap - i)
        for j in range(limit):
            res[i + j] += ai * b[j]
    return poly_trim(res)


def poly_mod(a, deg):
    return poly_trim(a[:deg])


def poly_mono(coeff, deg):
    if coeff == 0:
        return []
    res = [0] * (deg + 1)
    res[deg] = coeff
    return res


def poly_subst_sq(a):
    """Evaluate a(q) at q = t^2."""
    if not a:
        return []
    res = [0] * (2 * len(a) - 1)
    for i, c in enumerate(a):
        res[2 * i] = c
    return poly_trim(res)


def verify_series(max_deg=400):
    """Compute F(q) mod q^{max_deg+1} exactly in Z[q]."""
    F = [0] * (max_deg + 1)
    cur = [0] * (max_deg + 1)
    cur[0] = 1
    # cur holds prod_{k=m}^{max_deg} (1 - (-q)^k) mod q^{max_deg+1}
    for m in range(max_deg + 2, 1, -1):
        if m <= max_deg:
            sign = -1 if (m % 2 == 0) else 1  # coefficient of q^m in (1 - (-q)^m)
            for d in range(max_deg, m - 1, -1):
                cur[d] += sign * cur[d - m]
        if m >= 2 and m % 2 == 0:
            n = (m - 2) // 2
            shift = 2 * n
            if shift <= max_deg:
                for d in range(max_deg - shift + 1):
                    F[d + shift] += cur[d]

    squares_minus_1 = {m * m - 1 for m in range(1, isqrt(max_deg + 1) + 2) if m * m - 1 <= max_deg}
    for d in range(max_deg + 1):
        expected = 1 if d in squares_minus_1 else 0
        assert F[d] == expected, f"Mismatch at q^{d}: got {F[d]}, expected {expected}"

    assert F[1] == 0, "Coefficient of q^1 must be 0 (not 1)."
    nonzero = [d for d in range(max_deg + 1) if F[d] != 0]
    print(f"[PASS] Series F(q) verified exactly up to q^{max_deg}.")
    print(f"       [q^1] F(q) = {F[1]} (confirming A132411's a(1)=1 is absent).")
    print(f"       Nonzero exponents ({len(nonzero)} terms): {nonzero}")


def verify_algebraic_lemmas(max_M=12):
    """Verify selected finite-polynomial specializations used in the proof (general
    homogeneous identities and arbitrary-cutoff stabilization are proved in Lean)."""
    # Precompute Gaussian binomial polynomials G(n, r) in Z[q]
    max_N = 2 * max_M
    G = [[[] for _ in range(max_N + 1)] for _ in range(max_N + 1)]
    for n in range(max_N + 1):
        G[n][0] = [1]
    for n in range(max_N):
        for r in range(n + 1):
            # G(n+1, r+1) = q^{r+1} * G(n, r+1) + G(n, r)
            term1 = poly_mul(poly_mono(1, r + 1), G[n][r + 1])
            G[n + 1][r + 1] = poly_add(term1, G[n][r])

    def prod_1_minus_t(lo, hi):
        p = [1]
        for k in range(lo, hi + 1):
            p = poly_mul(p, poly_sub([1], poly_mono(1, k)))
        return p

    def prod_1_plus_t(lo, hi):
        p = [1]
        for k in range(lo, hi + 1):
            p = poly_mul(p, poly_add([1], poly_mono(1, k)))
        return p

    def prod_1_minus_t2(lo, hi):
        p = [1]
        for k in range(lo, hi + 1):
            p = poly_mul(p, poly_sub([1], poly_mono(1, 2 * k)))
        return p

    def A_poly(K, z_poly):
        # A_K(z) = sum_{m=0}^K z^m * prod_{k=m+1}^K (1 - t^k)
        res = []
        z_pow = [1]
        for m in range(K + 1):
            term = poly_mul(z_pow, prod_1_minus_t(m + 1, K))
            res = poly_add(res, term)
            z_pow = poly_mul(z_pow, z_poly)
        return res

    for M in range(1, max_M + 1):
        K = 2 * M
        mod_deg = 2 * M + 1

        # Lemma 1a: A_K(t) = 1
        assert A_poly(K, [0, 1]) == [1], f"A_{K}(t) != 1"

        # Lemma 1b: (1 - z) A_K(z) = A_K(z*t) - z^{K+1} tested at z = -t^2
        z = poly_mono(-1, 2)
        zt = poly_mono(-1, 3)
        lhs_1b = poly_mul(poly_sub([1], z), A_poly(K, z))
        z_pow = [1]
        for _ in range(K + 1):
            z_pow = poly_mul(z_pow, z)
        rhs_1b = poly_sub(A_poly(K, zt), z_pow)
        assert lhs_1b == rhs_1b, f"Lemma 1b failed at M={M}"

        # Lemma 1c: P_K^+(t) * A_K(-t) == P_K^-(t) (mod t^{K+1})
        P_plus = prod_1_plus_t(1, K)
        P_minus = prod_1_minus_t(1, K)
        A_neg = A_poly(K, [0, -1])
        assert poly_mod(poly_mul(P_plus, A_neg), mod_deg) == poly_mod(P_minus, mod_deg), \
            f"Lemma 1c failed at M={M}"

        # Lemma 2: prod_{k=1}^M (1 - t^{2k-1})^2 = sum_{r=0}^{2M} (-1)^{r-M} t^{(r-M)^2} G(2M, r)(t^2)
        lhs_2 = [1]
        for k in range(1, M + 1):
            f = poly_sub([1], poly_mono(1, 2 * k - 1))
            lhs_2 = poly_mul(lhs_2, poly_mul(f, f))
        rhs_2 = []
        for r in range(2 * M + 1):
            d = r - M
            sign = 1 if (d % 2 == 0) else -1
            term = poly_mul(poly_mono(sign, d * d), poly_subst_sq(G[2 * M][r]))
            rhs_2 = poly_add(rhs_2, term)
        assert lhs_2 == rhs_2, f"Lemma 2 failed at M={M}"

        # Lemma 3: (t^2; t^2)_M * G(2M, r)(t^2) = prod_{j=M-k+1}^M (1-t^{2j}) * prod_{j=M+k+1}^{2M} (1-t^{2j})
        P_even = prod_1_minus_t2(1, M)
        for r in range(2 * M + 1):
            k = abs(r - M)
            lhs_3 = poly_mul(P_even, poly_subst_sq(G[2 * M][r]))
            rhs_3 = poly_mul(prod_1_minus_t2(M - k + 1, M), prod_1_minus_t2(M + k + 1, 2 * M))
            assert lhs_3 == rhs_3, f"Lemma 3 failed at M={M}, r={r}"

        # Lemma 4: Euler distinct-odd finite identity
        P_odd = [1]
        for j in range(1, M + 1):
            P_odd = poly_mul(P_odd, poly_sub([1], poly_mono(1, 2 * j - 1)))
        assert poly_mul(P_plus, P_odd) == prod_1_minus_t2(M + 1, 2 * M), f"Lemma 4 failed at M={M}"

        # Gauss identity mod t^{2M+1}
        gauss = [1]
        for m in range(1, M + 1):
            sign = 1 if (m % 2 == 0) else -1
            gauss = poly_add(gauss, poly_mono(2 * sign, m * m))
        assert poly_mod(poly_mul(P_plus, gauss), mod_deg) == poly_mod(P_minus, mod_deg), \
            f"Gauss congruence failed at M={M}"

    print(f"[PASS] Selected finite-polynomial specializations verified exactly for M = 1..{max_M}.")


def verify_combinatorial_fine(max_N=60):
    """
    Verify the signed partition identity (whose mod-2 reduction is Fine's 1948 parity theorem)
    directly by DP for 1 <= N <= max_N and by direct enumeration for 1 <= N <= 35:
      sum_{lambda in D_odd(N)} (-1)^{even_parts(lambda)} = 1 if N is a positive square else 0.
    """
    # Exact DP for N = 1..max_N:
    # For each odd smallest part s = 2n+1, multiply by prod_{k >= s+1} (1 - (-1)^k q^k):
    # even k contributes -q^k (flipping (-1)^{even_cnt}), odd k contributes +q^k (preserving it).
    counts = [0] * (max_N + 1)
    for s in range(1, max_N + 1, 2):
        dp = [0] * (max_N + 1)
        dp[s] = 1
        for k in range(s + 1, max_N + 1):
            w = -1 if (k % 2 == 0) else 1
            for total in range(max_N, k - 1, -1):
                dp[total] += w * dp[total - k]
        for total in range(1, max_N + 1):
            counts[total] += dp[total]

    for N in range(1, max_N + 1):
        r = isqrt(N)
        expected = 1 if r * r == N else 0
        assert counts[N] == expected, f"Fine DP mismatch at N={N}: got {counts[N]}, expected {expected}"

    # Direct backtracking enumeration of all distinct-part partitions with odd min part up to N = 35
    enum_max = 35
    total_partitions = 0
    for N in range(1, enum_max + 1):
        signed_sum = 0
        count_even = 0
        count_odd = 0

        def bt(rem, start, is_first, even_cnt):
            nonlocal signed_sum, count_even, count_odd, total_partitions
            if rem == 0:
                total_partitions += 1
                if even_cnt % 2 == 0:
                    count_even += 1
                    signed_sum += 1
                else:
                    count_odd += 1
                    signed_sum -= 1
                return
            for p in range(start, rem + 1):
                if is_first and p % 2 == 0:
                    continue
                bt(rem - p, p + 1, False, even_cnt + (1 if p % 2 == 0 else 0))

        bt(N, 1, True, 0)
        r = isqrt(N)
        expected = 1 if r * r == N else 0
        assert signed_sum == expected, f"Enumeration mismatch at N={N}: got {signed_sum}, expected {expected}"

    print(f"[PASS] Signed distinct-part partition identity verified by DP up to N={max_N} and direct enumeration up to N={enum_max} ({total_partitions} partitions checked).")


if __name__ == "__main__":
    verify_series(400)
    verify_algebraic_lemmas(12)
    verify_combinatorial_fine(60)
    print("\nALL CHECKS PASSED.")
