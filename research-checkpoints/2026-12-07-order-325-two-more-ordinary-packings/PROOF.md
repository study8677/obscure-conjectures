# Two ordinary bipartite packings in the order-325 degree 36/37 row

We use the [coordinate-sector identities](../2026-12-07-order-325-bipartite-sector-traces/PROOF.md),
[short-residual filter](../2026-12-07-order-325-short-residual-and-rank9/PROOF.md),
and [parity and common-neighbor bounds](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md)
for this row. The degree-37 vertices induce the high graph. A
component in this note is the line graph of the indicated
connected simple bipartite base; the number of base edges is the
number of high vertices in the component. Its two parts have
sizes a (hubs) and b (leaves); "odd" and "even" refer to the
parity of all base vertex degrees.

## Exhaustive shape enumeration

* Odd 4-by-8 with 24 edges and odd 4-by-10 with 30 edges:
  every leaf has degree at most three and the edge count is
  3b. Each leaf omits exactly one hub. The four omission
  multiplicities are odd since b is even; sort them to quotient
  hub permutation.
* Even 3-by-10 with 20 edges: each leaf has degree two; the three
  omission counts are even. Again sort counts.
* Even 4-by-9 with 30 edges and even 4-by-10 with 32 edges:
  all leaves have degree two or four. There are three and four
  degree-two leaves, respectively. Their omitted hub pairs
  are recorded by six counts. Enumerate all weak compositions
  of the respective leaf count into six, keeping the orbit
  minimum under the 24 hub permutations. Each hub's total
  omission count is congruent to b modulo two.

These counts determine the base up to permuting leaves. Discard
disconnected bases and bases with any edge ij satisfying
deg(i)+deg(j)-2<6, the minimum induced high degree for this row.
The resulting profile counts in the table below are exhaustive
for the stated base classes.

## Rational trace certificates

For each base let y be a low's projection onto its component,
p the common projection, q=||y||², s=p·y, and k the number of
its high neighbors in the component. Then ||p||²=ab/(a+b)
and p has coordinates b/(a+b) on hubs and a/(a+b) on leaves.
The checker enumerates y by spanning-tree bit propagation and
takes the projection perpendicular to the signed side indicator.
It checks all remaining edge bits and q≤3. With
C=325/39−ab/(a+b), discard (1−s)²>C(3−q) by Cauchy–Schwarz;
also discard odd k when q≥9/4 by the short-residual condition
and even total parity.

For any set of sites J within one side let
v_J(y)=Σ_J y_i²−(Σ_J y_i)²/|J|. Its low sum is at least
(|J|−1)(9−Σ_J deg(i)/|J|). Indeed this zero-sum sector lies
in the component span perpendicular to p, so the full trace
is at least 9(|J|−1); each component high contributes
1−1/|J| if its root meets J and zero otherwise. Also
Σ_lows y_i=39p_i−deg(i). The checker uses the fixed rational
linear combinations in `choices` of these coordinate sums
and nonnegative sector terms to lower-bound Σ_lows q. To account
for pointwise deficits, consider n copies of a single pattern.
The sum of their residuals has outside common charge n(1−s),
and squared norm at most n(3−q)+n(n−1)(1−q), since distinct
full lows have dot at most 1. Cauchy–Schwarz gives
n[q−1+(1−s)²/C]≤2 for n>0. There are at most 241 lows, and
if k>21 two identical patterns would exceed the shared-neighbor
bound, so at most one is allowed. Subtract the resulting
multiplicity cap times each positive deficit. Every candidate
bound is valid separately, so take the maximum if two are
available, then the minimum across profiles.

For h base edges the component has rank a+b−1 and high trace 2h.
The [compressed-frame identity](../2026-12-07-order-325-balanced-trace-budget/PROOF.md)
converts a low trace lower bound L to a fractional middle trace
lower bound (2h+L−9(a+b−1)−30·39·ab/(325(a+b)))/25.

| Base | Profiles | Min. certified low trace | Min. fractional middle trace |
|---|---:|---:|---:|
| Odd 4-by-8, 24 edges | 1 | 251/2 | 649/250 |
| Even 4-by-9, 30 edges | 1 | 49248/403 | 129432/50375 |
| Odd 4-by-10, 30 edges | 2 | 940/7 | 67/25 |
| Even 3-by-10, 20 edges | 1 | 1596/13 | 604/325 |
| Even 4-by-10, 32 edges | 4 | 31447/245 | 15942/6125 |

The first three span-orthogonal components would require middle
trace at least 790421/100750. The fourth with two copies of the
fifth would require at least 562472/79625. Each exceeds the entire
middle trace budget of 6. This excludes both specified packings
without excluding the entire degree 36/37 spectrum.
