#!/usr/bin/env python3
"""
Independent verification script for the disproof of the OEIS A393794 uniqueness conjecture.
"""


def rev10(n: int) -> int:
    """Base-10 digit reversal with leading zeros dropped."""
    return int(str(n)[::-1])


def T(n: int) -> int:
    """The 1089-trick map T(n) = |n - rev(n)| + rev(|n - rev(n)|)."""
    d = abs(n - rev10(n))
    return d + rev10(d)


def a(n: int) -> int:
    """OEIS A393794 term a(n) = 110 * (10^(n+1) - 1) for n >= 1."""
    return 110 * (10 ** (n + 1) - 1)


def b(n: int) -> int:
    """Universal counterexample family b(n) = 10890 * (10^(n-1) + 1) for n >= 5."""
    return 10890 * (10 ** (n - 1) + 1)


def fib(k: int) -> int:
    """Standard Fibonacci sequence with F_1 = 1, F_2 = 1, F_3 = 2, ..."""
    if k <= 0:
        return 0
    x, y = 0, 1
    for _ in range(k):
        x, y = y, x + y
    return x


def generate_a001232(length: int) -> list[int]:
    """
    Generate all positive base-10 9-reverse-multiples k of exact digit length `length`
    (i.e. 10^(length-1) <= k < 10^length and rev10(k) = 9 * k) via outside-in
    carry-state backtracking.
    """
    if length <= 0:
        return []

    results: list[int] = []
    digits = [0] * length

    def backtrack(pos: int, carry_in: int, carry_out_needed: int) -> None:
        rpos = length - 1 - pos
        if pos > rpos:
            if carry_in == carry_out_needed:
                val = 0
                for d in digits:
                    val = val * 10 + d
                results.append(val)
            return
        if pos == rpos:
            # Middle digit d: 9*d + carry_in = 10*carry_out_needed + d
            start_d = 1 if pos == 0 else 0
            for d in range(start_d, 10):
                if 9 * d + carry_in == 10 * carry_out_needed + d:
                    digits[pos] = d
                    val = 0
                    for x in digits:
                        val = val * 10 + x
                    results.append(val)
            return

        # Outer pair (d_left = digits[pos], d_right = digits[rpos]):
        # Right equation: 9 * d_right + carry_in = 10 * next_carry_in + d_left
        # Left equation:  9 * d_left + next_carry_out = 10 * carry_out_needed + d_right
        start_left = 1 if pos == 0 else 0
        for d_left in range(start_left, 10):
            for d_right in range(10):
                if pos == 0 and d_right == 0:
                    continue
                rhs_right = 9 * d_right + carry_in
                if rhs_right % 10 != d_left:
                    continue
                next_carry_in = rhs_right // 10
                next_carry_out = 10 * carry_out_needed + d_right - 9 * d_left
                if 0 <= next_carry_out <= 8:
                    digits[pos] = d_left
                    digits[rpos] = d_right
                    backtrack(pos + 1, next_carry_in, next_carry_out)

    backtrack(0, 0, 0)
    results.sort()
    return results


def main() -> None:
    print("=== 1. Counterexample Witness Verification (n = 5, 9 digits) ===")
    x = 108910890
    assert len(str(x)) == 9
    assert T(x) == x
    assert x != a(5)
    assert T(a(5)) == a(5)
    print(f"x = {x}: rev(x) = {rev10(x)}, |x - rev(x)| = {abs(x - rev10(x))}, T(x) = {T(x)} == x")
    print(f"a(5) = {a(5)} != {x}. Uniqueness conjecture DISPROVED at n = 5.\n")

    print("=== 2. Universal Counterexample Family Verification (n = 5..100) ===")
    for n in range(5, 101):
        bn = b(n)
        an = a(n)
        assert len(str(bn)) == n + 4, f"Wrong digit length at n={n}"
        assert bn != an, f"Collision at n={n}"
        assert T(bn) == bn, f"Not fixed at n={n}"
        assert len(str(an)) == n + 4
        assert T(an) == an
    print("Verified a(n) and b(n) for all n in [5, 100]: all pass.\n")

    print("=== 3. Short-Length Edge-Case Checks for generate_a001232 ===")
    for L in (-1, 0, 1, 2, 3):
        assert generate_a001232(L) == [], f"Expected empty list for length={L}"
    print("Verified generate_a001232(L) == [] for L in {-1, 0, 1, 2, 3}.\n")

    print("=== 4. Exact Enumeration of Lifted Subfamily 10 * A001232 by Digit Length ===")
    print(f"{'n':>3} | {'digits (n+4)':>12} | {'count(10*A001232)':>17} | {'F_floor((n+1)/2)':>16} | sample fixed points")
    print("-" * 92)
    for n in range(1, 15):
        d = n + 4
        ks = generate_a001232(d - 1)
        expected_fib = fib((n + 1) // 2)
        assert len(ks) == expected_fib, f"Count mismatch at n={n}: got {len(ks)}, expected {expected_fib}"
        fps = [10 * k for k in ks]
        for k, fp in zip(ks, fps):
            assert 10 ** (d - 2) <= k < 10 ** (d - 1)
            assert rev10(k) == 9 * k
            assert len(str(fp)) == d
            assert T(fp) == fp
        assert a(n) in fps
        if n >= 5:
            assert b(n) in fps
        sample = ", ".join(str(v) for v in fps[:3]) + (" ..." if len(fps) > 3 else "")
        print(f"{n:>3} | {d:>12} | {len(fps):>17} | {expected_fib:>16} | {sample}")


if __name__ == "__main__":
    main()
