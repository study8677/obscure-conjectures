#!/usr/bin/env python3
"""
Independent computational verification of OEIS A309012
(Zhi-Wei Sun's Parity Conjecture for 16th-Power Residue Inversions, Jul 6, 2019).

Verifies:
1. All 60 displayed OEIS A309012 terms a(1)..a(60) (primes p = 2..281).
2. All three parity congruences of OEIS A309012 across all 302 odd primes p <= 2000
   (224 actual parity comparisons across p ≡ 1, 9 mod 16 and p ≡ 3, 5 mod 8;
   the remaining 78 primes have p ≡ 7 mod 8, where OEIS A309012 imposes no congruence):
   - Part 1: p ≡ 1 (mod 16)       => N_16(p) ≡ 0 (mod 2)
   - Part 2: p ≡ 9 (mod 16)       => N_16(p) ≡ |{0 < k < p/4 : (k/p) = 1}| (mod 2)
   - Part 3: p ≡ 3 or 5 (mod 8)   => N_16(p) ≡ floor((p - 3) / 8) (mod 2)
3. Direct verification of the master parity formula for all primes p ≡ 1 (mod 4), p <= 2000:
   (-1)^(N_16(p)) ≡ (-1)^((d/2) * t(t+1)/2) * (2d)^((p-1)/4) (mod p),
   where d = gcd(8, (p-1)/2) ∈ {8, 4, 2} and t = (p-1)/(2d).
4. Selected intermediate identities for odd primes p <= 500:
   - full_diff_sq_prod_mod4_eq1: ∏_{1 <= i < j <= m} (j^2 - i^2) ≡ -m! (mod p) for p ≡ 1 (mod 4)
   - two_pow_quarter_mod8_eq1: 2^((p-1)/4) ≡ (-1)^(legPosCount(p)) (mod p) for p ≡ 1 (mod 8)
   - full_diff_sq_prod_mod8_eq3: ∏_{1 <= i < j <= m} (j^2 - i^2) ≡ +1 (mod p) for p ≡ 3 (mod 8)
   - n16_mod2_eq_n2_add_k: N_16(p) ≡ N_2(p) + (p - 3)/8 (mod 2) for p ≡ 3 (mod 8), p >= 11
   - n2_even_mod8_eq3: N_2(p) ≡ 0 (mod 2) for p ≡ 3 (mod 8)
   - sum_qrList_dvd_p & paleyCount_eq: p | ∑_{r ∈ R} r and |{r ∈ R : (r+d) mod p ∈ R}| = 2k (p ≡ 3 mod 8, p >= 11)
"""

from __future__ import annotations
import math
import sys


def sieve_odd_primes(limit: int) -> list[int]:
    is_prime = [True] * (limit + 1)
    is_prime[0] = is_prime[1] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if is_prime[i]:
            for j in range(i * i, limit + 1, i):
                is_prime[j] = False
    return [p for p in range(3, limit + 1) if is_prime[p]]


def inv_count(seq: list[int]) -> int:
    """Exact inversion count |{(i, j) : 0 <= i < j < len(seq) and seq[i] > seq[j]}| via Fenwick tree."""
    vals = sorted(set(seq))
    rank = {v: idx + 1 for idx, v in enumerate(vals)}
    size = len(vals)
    bit = [0] * (size + 1)
    invs = 0
    for seen, x in enumerate(seq):
        r = rank[x]
        le = 0
        idx = r
        while idx > 0:
            le += bit[idx]
            idx -= idx & -idx
        invs += seen - le
        idx = r
        while idx <= size:
            bit[idx] += 1
            idx += idx & -idx
    return invs


def N_pow(p: int, e: int) -> int:
    m = (p - 1) // 2
    return inv_count([pow(i, e, p) for i in range(1, m + 1)])


def N16(p: int) -> int:
    return N_pow(p, 16)


def leg_pos_count(p: int) -> int:
    """|{0 < k < p/4 : (k/p) = 1}|."""
    exp = (p - 1) // 2
    return sum(1 for k in range(1, p // 4 + 1) if pow(k, exp, p) == 1)


def main() -> int:
    # 1. Check all 60 displayed OEIS A309012 terms (a(1) for p=2 is 0; a(2)..a(60) for odd primes p=3..281)
    oeis_data = [
        0, 0, 0, 0, 3, 3, 0, 16, 21, 43, 30, 62, 77, 99, 129, 146, 203, 187,
        228, 245, 252, 345, 372, 382, 402, 558, 570, 631, 663, 756, 901, 1114,
        961, 1325, 1398, 1253, 1571, 1470, 1601, 1795, 2024, 1988, 2349, 2014,
        2184, 2200, 2728, 3054, 3084, 3718, 3386, 3224, 3018, 3861, 3866, 4258,
        4361, 4418, 5110, 4724,
    ]
    all_primes_60 = [2] + sieve_odd_primes(300)[:59]
    assert len(all_primes_60) == len(oeis_data) == 60
    for idx, (p, expected) in enumerate(zip(all_primes_60, oeis_data), start=1):
        got = 0 if p == 2 else N16(p)
        assert got == expected, f"OEIS mismatch at a({idx}) (p={p}): got {got}, expected {expected}"
    print(f"[PASS] All {len(oeis_data)} displayed OEIS A309012 terms verified exactly (p = 2..{all_primes_60[-1]}).")

    # 2. Exhaustive verification of all 3 congruences + master parity formula for all odd primes p <= 2000
    limit = 2000
    primes = sieve_odd_primes(limit)
    counts = {"1 mod 16": 0, "9 mod 16": 0, "3 mod 8": 0, "5 mod 8": 0, "7 mod 8": 0}
    checked_master = 0

    for p in primes:
        n16 = N16(p)
        if p % 4 == 1:
            d = math.gcd(8, (p - 1) // 2)
            assert d in (2, 4, 8)
            t = (p - 1) // (2 * d)
            lhs_sign = 1 if n16 % 2 == 0 else p - 1
            exp_sign = (d // 2) * (t * (t + 1) // 2)
            rhs_sign = ((1 if exp_sign % 2 == 0 else p - 1) * pow(2 * d, (p - 1) // 4, p)) % p
            assert lhs_sign == rhs_sign, f"Master parity formula failed at p={p} (d={d}, t={t})"
            checked_master += 1

        if p % 16 == 1:
            counts["1 mod 16"] += 1
            assert n16 % 2 == 0, f"Part 1 failed at p={p}: N16={n16}"
        elif p % 16 == 9:
            counts["9 mod 16"] += 1
            lpc = leg_pos_count(p)
            assert n16 % 2 == lpc % 2, f"Part 2 failed at p={p}: N16={n16}, legPosCount={lpc}"
        elif p % 8 == 3:
            counts["3 mod 8"] += 1
            rhs = ((p - 3) // 8) % 2
            assert n16 % 2 == rhs, f"Part 3 (3 mod 8) failed at p={p}: N16={n16}, rhs={rhs}"
        elif p % 8 == 5:
            counts["5 mod 8"] += 1
            rhs = ((p - 3) // 8) % 2
            assert n16 % 2 == rhs, f"Part 3 (5 mod 8) failed at p={p}: N16={n16}, rhs={rhs}"
        else:
            assert p % 8 == 7
            counts["7 mod 8"] += 1

    parity_checked = counts["1 mod 16"] + counts["9 mod 16"] + counts["3 mod 8"] + counts["5 mod 8"]
    print(
        f"[PASS] Visited all {len(primes)} odd primes p <= {limit}: "
        f"{parity_checked} parity comparisons passed ({counts['7 mod 8']} primes ≡ 7 mod 8 impose no congruence):"
    )
    for cls, cnt in counts.items():
        print(f"       - p ≡ {cls:>8s}: {cnt:3d} primes")
    print(f"[PASS] Master parity formula verified for all {checked_master} primes p ≡ 1 (mod 4), p <= {limit}.")

    # 3. Selected intermediate identities across odd primes p <= 500
    small_primes = [p for p in primes if p <= 500]
    checked_diff_1 = 0
    checked_diff_3 = 0
    checked_wc = 0
    checked_paley = 0
    checked_n2_even = 0

    for p in small_primes:
        m = (p - 1) // 2
        if p % 4 == 1:
            prod = 1
            for i in range(1, m + 1):
                for j in range(i + 1, m + 1):
                    prod = (prod * (j * j - i * i)) % p
            fact_m = 1
            for t in range(1, m + 1):
                fact_m = (fact_m * t) % p
            assert prod == (-fact_m) % p, f"full_diff_sq_prod_mod4_eq1 failed at p={p}"
            checked_diff_1 += 1

            if p % 8 == 1:
                lpc = leg_pos_count(p)
                lhs = pow(2, (p - 1) // 4, p)
                rhs = 1 if lpc % 2 == 0 else p - 1
                assert lhs == rhs, f"two_pow_quarter_mod8_eq1 failed at p={p}"
                checked_wc += 1

        if p % 8 == 3:
            prod = 1
            for i in range(1, m + 1):
                for j in range(i + 1, m + 1):
                    prod = (prod * (j * j - i * i)) % p
            assert prod == 1, f"full_diff_sq_prod_mod8_eq3 failed at p={p}"
            checked_diff_3 += 1

            n2 = N_pow(p, 2)
            assert n2 % 2 == 0, f"n2_even_mod8_eq3 failed at p={p}: N2={n2}"
            checked_n2_even += 1

            if p >= 11:
                assert N16(p) % 2 == (n2 + (p - 3) // 8) % 2
                qr = {(i * i) % p for i in range(1, m + 1)}
                assert sum(qr) % p == 0, f"sum_qrList_dvd_p failed at p={p}"
                k = (p - 3) // 8
                for d in range(1, p):
                    cnt = sum(1 for r in qr if (r + d) % p in qr)
                    assert cnt == 2 * k, f"paleyCount_eq failed at p={p}, d={d}"
                checked_paley += 1

    print(f"[PASS] Selected intermediate identities verified for odd primes p <= 500:")
    print(f"       - full_diff_sq_prod_mod4_eq1: {checked_diff_1} primes")
    print(f"       - two_pow_quarter_mod8_eq1:   {checked_wc} primes")
    print(f"       - full_diff_sq_prod_mod8_eq3: {checked_diff_3} primes")
    print(f"       - n2_even_mod8_eq3:           {checked_n2_even} primes")
    print(f"       - n16_mod2_eq_n2_add_k / Paley / sum_qrList_dvd_p: {checked_paley} primes")
    print("[ALL CHECKS PASSED]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
