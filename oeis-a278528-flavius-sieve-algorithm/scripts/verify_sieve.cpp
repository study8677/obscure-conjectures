#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

// Exact Flavius sieve classification for n >= 1:
// Returns +r if n is eliminated in round r >= 1 (OEIS A278528),
// or -k if n survives forever at 1-based rank k >= 1 (OEIS A000960).
int64_t flavius_signed(int64_t n) {
    int64_t x = n;
    for (int64_t r = 1; ; ++r) {
        if (x <= r) return -x;
        if (x % (r + 1) == 0) return r;
        x -= x / (r + 1);
    }
}

// Verbatim Kurkov iterative algorithm (OEIS A278528, May 19, 2025):
// Start with A := n, B := n - 1, C := 0, m := 0
// Until A = B:
//   m := m + 1
//   C := A - B
//   A := abs(A - m - (A mod m))
//   B := abs(B - m - (B mod m))
// Return [C > 0] * C
struct KurkovResult {
    int64_t output;   // [C > 0] * C
    int64_t final_C;  // signed C upon termination
    int64_t steps;    // exact stopping time T (= final m)
};

KurkovResult kurkov_algo(int64_t n) {
    int64_t A = n;
    int64_t B = n - 1;
    int64_t C = 0;
    int64_t m = 0;
    while (A != B) {
        ++m;
        C = A - B;
        A = std::llabs(A - m - (A % m));
        B = std::llabs(B - m - (B % m));
    }
    return {C > 0 ? C : 0, C, m};
}

int main() {
    // 1. Check first 120 terms from OEIS A278528 data
    const std::vector<int> oeis_a278528 = {
        0,1,0,1,2,1,0,1,3,1,2,1,0,1,4,1,2,1,0,1,3,1,2,1,5,1,0,1,2,1,
        6,1,3,1,2,1,4,1,0,1,2,1,7,1,3,1,2,1,0,1,5,1,2,1,4,1,3,1,2,1,
        8,1,0,1,2,1,9,1,3,1,2,1,6,1,4,1,2,1,0,1,3,1,2,1,5,1,10,1,2,1,
        0,1,3,1,2,1,4,1,7,1,2,1,11,1,3,1,2,1,0,1,5,1,2,1,4,1,3,1,2,1
    };
    for (size_t i = 0; i < oeis_a278528.size(); ++i) {
        int64_t n = static_cast<int64_t>(i + 1);
        int64_t s = flavius_signed(n);
        int64_t a_n = s > 0 ? s : 0;
        if (a_n != oeis_a278528[i]) {
            std::cerr << "OEIS A278528 mismatch at n=" << n << "\n";
            return 1;
        }
    }
    std::cout << "Verified first " << oeis_a278528.size() << " terms of OEIS A278528.\n";

    // 2. Stress test all 1 <= n <= 10,000,000 against:
    //    (a) Kurkov conjecture: [C > 0] * C == a(n)
    //    (b) Signed classification: C == +r (eliminated in round r) or C == -k (k-th survivor in A000960)
    //    (c) Exact stopping time: T == |C| + 1
    const int64_t N = 10000000;
    int64_t survivor_count = 0;
    int64_t max_steps = 0;
    int64_t max_steps_n = 0;
    for (int64_t n = 1; n <= N; ++n) {
        int64_t expected_signed = flavius_signed(n);
        if (expected_signed < 0) {
            ++survivor_count;
            if (-expected_signed != survivor_count) {
                std::cerr << "Survivor rank mismatch at n=" << n << "\n";
                return 1;
            }
        }
        auto res = kurkov_algo(n);
        int64_t expected_output = expected_signed > 0 ? expected_signed : 0;
        if (res.output != expected_output ||
            res.final_C != expected_signed ||
            res.steps != std::llabs(res.final_C) + 1) {
            std::cerr << "MISMATCH at n=" << n
                      << ": expected_signed=" << expected_signed
                      << ", final_C=" << res.final_C
                      << ", output=" << res.output
                      << ", steps=" << res.steps << "\n";
            return 2;
        }
        if (res.steps > max_steps) {
            max_steps = res.steps;
            max_steps_n = n;
        }
    }
    std::cout << "Verified ALL 1 <= n <= " << N << ":\n"
              << "  mismatches      = 0\n"
              << "  survivors found = " << survivor_count << " (matches local survivor rank recurrence exactly)\n"
              << "  max_steps       = " << max_steps << " (at n = " << max_steps_n << ")\n";
    return 0;
}
