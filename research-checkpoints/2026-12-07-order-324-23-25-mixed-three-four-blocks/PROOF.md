# Three- and four-mark blocks at a site of high degree

Start with the intersection of the [new outside-packing survivors](../2026-12-07-order-324-23-25-cap16-repacking) and the [four-positive-block survivors](../2026-12-07-order-324-23-25-four-positive-blocks). We consider a nonstar ordinary bipartite host on v≥33 sites, and a site x of degree d equal to 14 or 16. It is unmarked, by the weighted site bound, and each opposite neighbor is safe. Let a be the size of x's side and b the other size. For any two distinct neighbors y,z of x, the frame value on their contrast equals (2(27-d)-2m), with m the number of lows positively marking both. Since the contrast has squared norm two, that value is at least 18. Thus (mle c=18-d).

Fix an incident edge xy. Two lows selecting four sites in the x clique have at most one common opposite mark, by the preceding four-positive-block result. We now give a condition under which a low selecting four and one selecting exactly three cannot share two places in that clique. A possible fourth mark of the three-selection low on the opposite side cannot be a negative mark on a neighbor of x, since x is unmarked. Therefore it cannot reduce raw overlap on the four-selection low's support. If a fourth mark exists, the three-selection low's alternating signed sum has magnitude two or four. Their projected dot product is at least (2-8/v) or (2-16/v), respectively. The product of their residual norms is at most (8/v) or (16/v), respectively. As v≥33, either case gives full inner product greater than one and is impossible.

For a pure three-mark low, put (D_0=12v-ab), (z_m=v-ma), and
[
r_4=16D_0-z_4^2,quad r_3=(v+9)D_0-z_3^2,quad
U=(v-12)D_0+z_4z_3.
]
The residual common vector has squared norm (D_0/v); a pure m-mark low has residual charge (z_m/v). Subtracting its component along that vector, the remaining squared-norm upper bounds are (r_4/(vD_0)) and (r_3/(vD_0)). If either is negative that kind of low cannot occur. Otherwise the two-mark overlap would give full dot product at least (1+(U-sqrt{r_4r_3})/(vD_0)); hence it is impossible when (U>0) and (U^2>r_4r_3). These are the exact integer tests in the script.

Whenever the mixed overlap is impossible, let f and t count the low neighbors of high xy selecting exactly four and exactly three in x's clique. The triples other than y from the f lows are disjoint, and excluded from the t pairs. Thus (3fle d-1), (2tle c(d-1-3f)), and (f+tle l), the number of low neighbors. The total mixed triangle contribution at x is at most
[
min(c(d-1),3f+2t+l-f-t).
]
The verifier maximizes this integer expression and checks the finite endpoint table. For d=14 and d=16, only opposite degree one meets the full required triangle count when the mixed overlap is forbidden, even using the ordinary upper bounds at the other endpoint. If such a site existed the connected host would be a star. Since degree fifteen was already excluded for v≥33, this gives a degree-thirteen cap on x's side whenever the geometric test holds. In the tested census the larger side has degree at most a≤11, so only the smaller side needs the new cap.

The code takes the exact intersection of the predecessor censuses, applies the additional side cap in the [joint degree histogram search](../2026-12-07-order-324-23-25-joint-degree-rank), and checks the digest and extrema of survivors. This is not a solution of the full spectral row.
