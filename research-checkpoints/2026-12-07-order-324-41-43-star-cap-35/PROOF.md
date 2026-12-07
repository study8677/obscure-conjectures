# The bound of 35 for a large star

In the degree-41/43 row (152 lows, 172 highs), take a large ordinary bipartite base that is a star with s≥25 leaves, hence s high vertices. Those highs form a clique, so each has high-induced degree s−1 and s≤44. Use the [sparse marks and contrast bound](../2026-12-07-order-324-41-43-joint-four-mark-budget/PROOF.md): a low uses at most four marks, and any pair of star leaves must have at least 16 distinguishing lows.

The center cannot carry a negative mark since all its s neighbors would then need positive marks. Let A count the lows with a positive center mark. When the center mark is zero, any leaf mark is positive; when the center mark is positive, any leaf mark is negative (otherwise the edge adjacency bit would be two). The latter low can have at most three leaf marks. Let M be the total number of leaf marks, counted without signs, and N₋ the total number of negative leaf marks; N₋≤3A.

A star high corresponding to a leaf has ordinary high-induced degree s−1. Its degree in the full graph is 43, so the sum of all low adjacency bits along each star edge equals 44−s. Each such bit equals the center mark plus the leaf mark. Thus the signed total on each leaf is 44−s−A, and
`M=s(44−s−A)+2N₋≤s(44−s)`
since s≥25.

If a low has b marked leaves then its adjacency bits differ on exactly b(s−b) unordered leaf pairs: with center mark zero the marks pick the ones, and with center mark one they pick the zeros. Each of the s(s−1)/2 pairs needs at least 16 distinguishing lows. Summing and using Cauchy–Schwarz on the 152 integers b gives
`8s(s−1)≤Σ b(s−b)≤sM−M²/152`.
Here M≤608 since each low has at most four marks. For s≥25 the upper expression is increasing in M on [0,608], since its derivative is at least 25−2·608/152=17. If 36≤s≤44 then the upper bound s(44−s) on M lies in [0,608], and even substituting that upper bound yields strictly less than 8s(s−1), by the exact nine-integer check. Thus s≤35.
