# Extension of the exact arithmetic screens to orders 210–215

This checkpoint changes only the order interval in the
[order-204–209 arithmetic method](../2026-12-05-orders-204-209-arithmetic/).
It uses both independent corrected spectral enumerators,
then the same integral rank-one, integral rank-two lattice
and coupled-coordinate, zero-support, and quadratic rank-one
filters. Their scripts are referenced by `replay.sh` and are
already in this repository; all outputs are compared against
the exact ledgers in this checkpoint.

The initial necessary spectra at 210, 211, 212, 213, 214, 215
number 24, 0, 6, 1, 1, 1. Every quadratic candidate has a
nonsquare obstruction. The retained integral ledgers have
six rows at 210 and one at 215; a seventh tested 210 row
is separately excluded by the zero-support screen. Thus
no spectrum at any of 211–214 can occur. The six 210 rows
include the [independently excluded degree-23/28 spectrum](../2026-12-05-order-210-degree-23-28/),
so the remaining order-210 work is these five cases:

| Low/high degrees | Positive roots | Multiplicities | Number of highs |
|---|---|---|---:|
| 26/28 | 4, 21, 30 | 3, 62, 144 | 87 |
| 27/28 | 5, 21, 30 | 4, 48, 157 | 68 |
| 33/40 | 2, 30, 42 | 2, 54, 153 | 160 |
| 38/39 | 1, 35, 42 | 3, 69, 137 | 192 |
| 44/46 | 8, 35, 48 | 2, 34, 173 | 135 |

The order-215 survivor has degrees 46/48, positive roots
2, 43, 50 with multiplicities 3, 42, 169 and 186 highs.
These are necessary spectra, not graph constructions.
