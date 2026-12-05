# Exact upper capacities from joint degree totals

In a feasible one-direction population pattern, let (l_k,u_k)
be the low-count interval for value (k) from the [moment
lemma](../2026-12-05-order-192-rank5-dual-moment-counts/PROOF.md).
Exactly 84 rows are low, so sharpen the interval to
[
 max(l_k,84-	extstylesum_{j
e k}u_j)
 le L_kle
 min(u_k,84-	extstylesum_{j
e k}l_j).
]
If (t_k) is the required total of value (k), the high count is
(t_k-L_k). Subtract mandatory rows to bound the additional count
of each color at each value. Every single profile over that color
and value satisfies the same upper bound. Take the maximum allowed
upper bound over all surviving signs and population patterns; this
preserves every actual profile. Apply the resulting capacities to
all directions and repeat until they stabilize. A group with no
feasible pattern cannot occur. Earlier count and profile filters
are unchanged, and a surviving group is not an existence claim.

| Low basis rows | First pairing | Previous survivors | Excluded here | Survive |
|---:|---:|---:|---:|---:|
| 1 | 1 | 5,007 | 190 | 4,817 |
| 0 | −1 | 3,110 | 110 | 3,000 |
| 0 | −2 | 1,247 | 241 | 1,006 |

Run `bash replay.sh` from a complete checkout. It regenerates the
three candidate cohorts through the earlier passes, compares every
decision in this pass, and independently checks 24 sampled decisions
with Python. Requires C++17, Python 3, zstd, sha256sum and ordinary
shell tools. No numerical solver is used in replay.
