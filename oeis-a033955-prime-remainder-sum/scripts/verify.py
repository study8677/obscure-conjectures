#!/usr/bin/env python3
"""
Independent finite computational checks for OEIS A033955 and the finite
witnesses / spot-check ranges accompanying the universal formal proof in
lean/OEISA033955.lean (Alonso del Arte's Conjecture, Jul 27, 2026):
  1. Exact match on all 53 published OEIS prefix terms and verification of
     a(n) > prime(n) for 7 <= n <= 10000 (with unique fixed point n = 6).
  2. Exhaustive verification of the 10 small primes in [17, 56] and all 14
     four-prime witness intervals covering [57, 6401].
  3. Finite-range spot-checks of the primorial bound (1 <= n <= 500), the
     four integer induction constants, (s+1)^(24s+12) < 4^(s^2) (80 <= s <= 150),
     Erdős's prime-count inequality (5 <= m <= 200), and r*(r+1) > 2m+1
     (3200 <= m <= 3500). Universal proofs for all n are established in Lean 4.
"""

import math
from typing import List, Tuple

OEIS_PREFIX = [
    0, 1, 3, 4, 8, 13, 18, 27, 29, 46, 56, 70, 74, 88, 98, 134, 147, 171,
    200, 217, 252, 274, 309, 323, 348, 418, 448, 471, 522, 571, 629, 685,
    739, 777, 793, 853, 954, 997, 1002, 1120, 1148, 1220, 1338, 1419, 1466,
    1540, 1615, 1573, 1633, 1707, 1825, 1892, 1986,
]

# 14 explicit 4-prime witness intervals covering every integer N in [57, 6401]
LADDER: List[Tuple[int, int, Tuple[int, int, int, int]]] = [
    (57, 73, (37, 41, 43, 47)),
    (74, 86, (47, 53, 59, 61)),
    (87, 116, (59, 61, 67, 71)),
    (117, 152, (79, 83, 89, 97)),
    (153, 206, (107, 109, 113, 127)),
    (207, 296, (149, 151, 157, 163)),
    (297, 416, (211, 223, 227, 229)),
    (417, 610, (307, 311, 313, 317)),
    (611, 890, (449, 457, 461, 463)),
    (891, 1307, (659, 661, 673, 677)),
    (1308, 1936, (971, 977, 983, 991)),
    (1937, 2878, (1447, 1451, 1453, 1459)),
    (2879, 4283, (2143, 2153, 2161, 2179)),
    (4284, 6401, (3203, 3209, 3217, 3221)),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def first_n_primes(count: int) -> List[int]:
    # Sieve with generous upper bound
    limit = max(100, int(count * (math.log(count) + math.log(math.log(count)) + 2)))
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * len(range(p * p, limit + 1, p))
    primes = [i for i, flag in enumerate(sieve) if flag]
    assert len(primes) >= count
    return primes[:count]


def verify_a033955(max_n: int = 10000) -> None:
    primes = first_n_primes(max_n)
    print(f"[1] Checking A033955 for n = 1..{max_n} (p_{max_n} = {primes[-1]})...")
    fixed_points = []
    min_ratio_gt6 = (float("inf"), -1, -1, -1)
    for idx in range(max_n):
        n = idx + 1
        pn = primes[idx]
        an = sum(pn % primes[k] for k in range(idx))
        if idx < len(OEIS_PREFIX):
            assert an == OEIS_PREFIX[idx], f"Mismatch at n={n}: got {an}, expected {OEIS_PREFIX[idx]}"
        if an == pn:
            fixed_points.append((n, pn, an))
        if n <= 5:
            assert an < pn, f"Expected a({n}) < p_{n}"
        elif n == 6:
            assert an == pn == 13
        else:
            assert an > pn, f"Counterexample at n={n}: a({n})={an} <= p_{n}={pn}"
            ratio = an / pn
            if ratio < min_ratio_gt6[0]:
                min_ratio_gt6 = (ratio, n, pn, an)
    assert fixed_points == [(6, 13, 13)], f"Unexpected fixed points: {fixed_points}"
    print(f"    OK! Exact match on all {len(OEIS_PREFIX)} OEIS prefix terms.")
    print(f"    Unique fixed point in 1..{max_n}: n=6 (a(6)=p_6=13).")
    print(f"    Minimum ratio a(n)/p_n for 7 <= n <= {max_n}: "
          f"n={min_ratio_gt6[1]} (p={min_ratio_gt6[2]}, a={min_ratio_gt6[3]}, ratio={min_ratio_gt6[0]:.4f}).")


def verify_small_and_ladder() -> None:
    print("[2] Checking small primes [17, 56] and 14-interval 4-prime ladder [57, 6401]...")
    small_primes = [p for p in range(17, 57) if is_prime(p)]
    for p in small_primes:
        rsum = sum(p % q for q in range(2, p) if is_prime(q))
        assert rsum > p, f"Failed at p={p}: remSum={rsum}"
    print(f"    OK! All {len(small_primes)} primes in [17, 56] satisfy remSum(p) > p.")

    prev_u = 56
    for lo, hi, qs in LADDER:
        assert lo == prev_u + 1, f"Gap between {prev_u} and {lo}"
        q1, q2, q3, q4 = qs
        assert q1 < q2 < q3 < q4 < lo
        assert all(is_prime(q) for q in qs)
        assert hi < 2 * q1
        assert sum(qs) < 3 * lo
        # Also verify the direct lower bound for endpoints
        for N in (lo, hi):
            assert sum(N % q for q in qs) == 4 * N - sum(qs) > N
        prev_u = hi
    assert prev_u == 6401
    print(f"    OK! All {len(LADDER)} intervals seamlessly cover [57, 6401] with 4 certified primes each.")


def verify_erdos_bounds() -> None:
    print("[3] Running finite-range Erdős & exponential spot-checks...")
    # Primorial bound Theta(n) <= 4^(n-1) for 1 <= n <= 500
    theta = 1
    for n in range(1, 501):
        if is_prime(n):
            theta *= n
        assert theta <= 4 ** (n - 1), f"Primorial bound failed at n={n}"

    # Pure-Nat base constants for induction on (s+1)^(24s+12) < 4^(s^2)
    assert 81 ** 10 < 2 ** 64
    assert 82 ** 3 < 2 ** 20
    assert 82 ** 12 < 2 * (81 ** 12)
    assert 83 ** 12 < 2 * (82 ** 12)

    # Check (s+1)^(24s+12) < 4^(s^2) directly for 80 <= s <= 150
    for s in range(80, 151):
        assert (s + 1) ** (24 * s + 12) < 4 ** (s * s), f"Failed at s={s}"

    # Verify Erdős's exact prime-count inequality for m in [5, 200]
    for m in range(5, 201):
        s = math.isqrt(2 * m)
        r = sum(1 for q in range(m + 1, 2 * m + 1) if is_prime(q))
        assert 4 ** (m - (2 * m) // 3) <= (2 * m + 1) * ((2 * m) ** (s + r))

    # Verify both r >= s + 1 and r*(r+1) > 2m+1 for all m in [3200, 3500]
    for m in range(3200, 3501):
        s = math.isqrt(2 * m)
        r = sum(1 for q in range(m + 1, 2 * m + 1) if is_prime(q))
        assert r >= s + 1
        assert r * (r + 1) > 2 * m + 1
    print(
        "    OK! Verified the 4 induction constants and finite spot-check ranges "
        "(primorial 1<=n<=500, exponential 80<=s<=150, Erdős bound 5<=m<=200, "
        "both r>=s+1 and r*(r+1)>2m+1 for 3200<=m<=3500)."
    )


if __name__ == "__main__":
    verify_a033955(10000)
    verify_small_and_ladder()
    verify_erdos_bounds()
    print("\nALL CHECKS PASSED SUCCESSFULLY!")
