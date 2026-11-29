#include <iostream>
#include <cstdint>
#include <cstdlib>
#include <vector>

static inline uint64_t rev(uint64_t x) {
    uint64_t r = 0;
    while (x > 0) {
        r = r * 10 + (x % 10);
        x /= 10;
    }
    return r;
}

static inline uint64_t T(uint64_t x) {
    uint64_t rx = rev(x);
    uint64_t d = (x >= rx) ? (x - rx) : (rx - x);
    return d + rev(d);
}

int main() {
    uint64_t limit = 1000000000ULL; // all non-negative integers up to 9 digits (0..999,999,999)
    std::cout << "Searching all x in [0, " << (limit - 1) << "] for T(x) == x...\n";
    uint64_t count = 0;
    for (uint64_t x = 0; x < limit; ++x) {
        if (T(x) == x) {
            int digits = (x == 0) ? 1 : 0;
            uint64_t tmp = x;
            while (tmp > 0) { digits++; tmp /= 10; }
            std::cout << "Fixed point: x = " << x << " (" << digits << " digits)\n";
            count++;
        }
    }
    std::cout << "Total fixed points in [0, " << (limit - 1) << "]: " << count << "\n";
    return 0;
}
