# Minimum induced high degrees in five spectral rows

Consider the [five candidate Laplacian rows](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md). Let (ell,H) be the low and high graph degrees, (x,y,M) the three positive Laplacian roots, (N) the order, and (d=M-ell) the squared Gram norm at a low in (Q=MI-L); a high has squared norm two. In all five rows the nonzero spectrum of Q is bounded below by nine, so (B=Q^2-9Q) is positive semidefinite.

For two distinct graph vertices u,v, let C be their number of common neighbors and A their adjacency indicator. Squaring Q in coordinates gives
[
B_{uv}=C+(Q_{uu}+Q_{vv}-9)A.
]
At a vertex of graph degree D, the diagonal is (Q_{uu}^2+D-9Q_{uu}). Thus (B_{uu}=H-14) at a high and (B_{vv}=K=d^2+ell-9d) at a low. For an adjacent high pair the number of common neighbors is at most (H-9), by the PSD inequality (B_{uv}≤sqrt{B_{uu}B_{vv}}). For an adjacent high and low pair it is at most
[
  U=leftlfloorsqrt{(H-14)K}
ight
floor+7-d.
]

Fix a high with h induced high neighbors and T triangles. Each triangle is counted twice by summing its common-neighbor counts with each of its graph neighbors. Therefore
[
  2T le h(H-9)+(H-h)U.
]
On the other hand, since the graph is connected and (L{f1}=0), the spectrum gives
((L-xI)(L-yI)(L-MI)=-(xyM/N)J).
For this high, (L^2) has diagonal (H^2+H), and (L^3) has diagonal (H^3+2H^2+ell H+(H-ell)h-2T). Substitution gives
[
2T=C_0+(H-ell)h,qquad
C_0=H^3+2H^2+ell H-(x+y+M)(H^2+H)
 +(xy+xM+yM)H-xyM+xyM/N.
]
In addition to the inequality, (C_0+(H-ell)h) must be even since (T) is integral. The replays enumerate (0≤h≤H) with both constraints:

| Order | Degrees | (C_0) | (U) | Lower bound on (h) |
|---:|:---|---:|---:|---:|
| 324 | 23,25 | 312 | 8 | 19 |
| 324 | 31,34 | 697 | 16 | 27 |
| 324 | 41,43 | 1280 | 27 | 24 |
| 325 | 32,33 | 678 | 20 | 6 |
| 325 | 36,37 | 902 | 24 | 6 |

This is a vertex-wise necessary constraint for each candidate row, independent of the representation or structure of its high components. No whole row is excluded in this checkpoint.
