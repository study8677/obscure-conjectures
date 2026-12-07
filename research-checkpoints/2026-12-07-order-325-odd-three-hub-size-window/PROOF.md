# An exact local size test for ordinary odd three-hub components

In the order-325 degree 36/37 row, consider an ordinary high
component whose connected simple bipartite base has parts 3
and b with b≥3 and all base degrees odd. Write h for its
number of edges. Use the established
[minimum induced high degree six](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md)
and [site degree cap thirteen for odd bases](../2026-12-07-order-325-odd-hubs-cap13/PROOF.md).

Let t=(h−b)/2. These local constraints on the base are
satisfiable exactly when t is an integer in [1,13] and
h is odd with 3a(t)≤h≤39, where

* a(5)=5;
* a(t)=7 for t=1,2,3,4,6;
* a(t) is the least odd integer at least t for 7≤t≤13.

Necessity in the full graph is all that is used here.
Sufficiency only constructs a base passing the stated local
constraints, not a component embedded in an actual graph.

## Proof

A leaf on the b side has degree one or three. Exactly t
leaves are full, meaning adjacent to all three hubs, and
b−t are private to their unique hub. A connected base needs
at least one full leaf. For each hub i let d_i=t+s_i, where
s_i is its number of private leaves. The line degree of a
full-leaf edge is d_i+3−2=d_i+1, so d_i≥5. The line degree
of a private-leaf edge is d_i+1−2=d_i−1, so if s_i>0 then
d_i≥7. Also d_i is odd and d_i≤13. The allowed possibilities
for d_i therefore form the progression a(t),a(t)+2,…,13:
when t≤4 or t=6, degree five cannot occur, and when t=5
it can occur exactly at a hub with no private leaves.
For larger t the lower bound is the first odd integer
at least t. Hence their sum h is odd and lies in the claimed
window, and t≤13.

Conversely, set n=(h−3a)/2 and c=(13−a)/2. Then 0≤n≤3c.
Fill three slots of capacity c, putting as much as possible
in the first, then as much as possible in the second, and
the remainder in the third. The three terms x_i give
d_i=a+2x_i in the allowed progression with sum h. Assign
t full leaves shared by the hubs and d_i−t private leaves to hub i.
The total number of leaves is t+Σ_i(d_i−t)=h−2t=b.
The constructed simple base is connected through its full
leaves, all degrees are odd, and every line degree is at
least six by the two edge formulas. This proves the local
equivalence.

For example, odd 3-by-7 with 15 edges and odd 3-by-11
with 19 edges give t=4; odd 3-by-13 with 19 edges gives
t=3. All would need at least 21 edges and are impossible.
The exact checker counts 97 local size pairs and 185
unlabeled hub-degree profiles within the order-325 row's
84-high budget, without asserting they survive other tests.
