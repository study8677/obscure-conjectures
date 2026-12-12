# Even orders of OEIS A238822: exact count and golden-ratio correction

For a positive even integer n, the number of equilateral triangles each of whose sides is contained in a side or diagonal segment of the regular 3n-gon is
$$
\frac{n^4+3n^3-6n^2+6n}{2}-6n\,\mathbf 1_{10\mid n}.
$$
Triangles are counted as vertex sets. This is an even extension of the OEIS A238822 count, not the original odd-only conjecture in revision 32. The odd result already has a public proof in Left to Solve PR #77304. This derivation uses Poonen–Rubinstein, Theorem 3 and Table 1 (arXiv:math/9508209v3, §3) for minimal vanishing sums of six or fewer roots. The Lean formalization instead reduces directly to a computationally certified normalized table, without assuming that classification in Lean.

## Geometry and the cube

Write n=2k and m=3n=6k. Number the vertices of the unit-circle polygon by j modulo m, at argument 2πj/m. A chord line has normal argument πt/m (modulo π) where t=i+j modulo m for its endpoints i,j. An equilateral triangle has three side-line directions in one residue class modulo n. There are exactly n such classes. For each 0≤t_0<n take normals t=t_0, t_0+2n, t_0+4n in units π/m; these are spaced by 2π/3, and orient each class uniquely. Distinct chords with the same normal direction have distinct support values since a line intersects the unit circle in at most two points. Conversely a line in this direction is a chord exactly when it has signed support cos(πd/m) for an integer 0<d<m with d≡t (mod 2); its endpoints in the cyclic indexing are (t−d)/2 and (t+d)/2 modulo m. Use the centered variable x=d−3k, with −3k<x<3k.

For two normals separated by 2π/3, write their angular half-openings as α=πd/m and β=πe/m. The endpoints of the second chord have signed projections onto the first normal with angular distances |2π/3−β| and min(2π/3+β,4π/3−β) from that normal, the former no larger than the latter. The first chord is the line of projection cos α. As cosine decreases on [0,π], the endpoints are on opposite closed sides of this line precisely when α lies in this distance interval. Then the second segment meets the first line inside the closed disk; the intersection of that line with the disk is precisely its first original chord segment. Including equalities accounts for shared vertices without requiring strict crossing. Thus the chord segments meet iff |d−e|≤2n and 2n≤d+e≤4n. The same applies to any pair in the direction class by cyclic ordering.

Three lines in the fixed directions give a nondegenerate equilateral triangle precisely when they are not concurrent; the triangle is then supported by the chord segments precisely when all three pairwise intersections lie on the segments. This gives a one-to-one count: the three triangle sides determine their support lines, no direction class is repeated, and every eligible nonconcurrent triple produces exactly the vertex set of the pairwise intersections.

The centered parameters x,y,z must have the same parity. In fact the offset parity is t_0−3k modulo 2 and each parity occurs in exactly k of the n direction classes. Hence we may count both parities together, multiplying the result by k. The three pair constraints are |x+y|,|y+z|,|z+x|≤2k and |x−y|,|y−z|,|z−x|≤4k. The folding
$$
u=(x+y)/2,\quad v=(y+z)/2,\quad w=(z+x)/2
$$
maps this set to the integer cube [-k,k]^3; its inverse (u−v+w,u+v−w,−u+v+w) automatically gives same parity and the difference bounds. Requiring strict −3k<x,y,z<3k excludes exactly the six corners with mixed signs, since each failure attains one extreme of a signed sum of three coordinates bounded by k. Thus the combined-parity candidate list has (2k+1)^3−6 entries.

## Which triples are concurrent?

The normals sum to zero, with the first two independent. The three lines are concurrent exactly when their signed supports sum to zero. Here cos(πd/m)=−sin(πx/m), hence concurrency is equivalent to a six-term relation: putting ζ=e^{π i/m}, the sum of roots with exponents
$$
(x,y,z,m-x,m-y,m-z)
$$
modulo 2m is zero. Three entries, x,y,z, lie in the open right semicircle; the other three are their images in the open left semicircle under r↦m−r. Thus this reflection preserves the six-root multiset.

**Opposite pair.** A pair of opposite roots must use one from each semicircle, so is characterized by two original offsets summing to zero (possibly two reflected copies of the same zero offset). If distinct offsets supply the pair, their sine terms cancel and the remaining offset is zero. If one zero offset supplies both roots of the pair, the other two sine terms sum to zero, and strict monotonicity of sine on the right semicircle forces them to be opposite. Conversely (0,t,−t) is always concurrent. Valid parity forces t even, −n≤t≤n, hence the family size is 1+6k=3n+1.

**Two three-cycles.** If there is no opposite pair and the six-root sum is reducible, it is the union of two rotated three-cycles: all minimal blocks have size at least two, no block of size two occurs, so two blocks of size three are the only partition. At least one cycle has two roots in the right semicircle; call their offsets x<z. Their positive difference is 2n (the other possibility 4n does not fit within a semicircle), and the third root, in the left semicircle has exponent x+4n modulo 6n. Its reflection corresponds to the middle original offset y=−n−x; indeed −3n/2<x<−n/2 makes −n/2<y<n/2 and n/2<z<3n/2. Conversely (x,−n−x,x+2n) in this range directly gives a three-cycle and its reflected cycle, and satisfies the pair inequalities, with x+y=−n, y+z=n, z−x=2n. Since n is even, these offsets have identical parity. The integer x ranges over n−1 possibilities, and x=−n is the only opposite-pair overlap. The triple entries are distinct and ordered, leaving 6(n−2) ordered solutions in this disjoint family.

**The minimal exceptional sum.** A six-term minimal relation is a rotation of the shape R5:R3 by Poonen–Rubinstein (loc. cit.). In units 2π/30 its exponents are {5,6,12,18,24,25}: the four nonidentity fifth roots and the two sixth roots with exponents ±5. This set is closed under negation and has no nonidentity translational stabilizer on the circle: the sorted cyclic adjacent gaps 1,6,6,6,1,10 have a unique gap of length 10, whose endpoints a stabilizing rotation must fix. Since the actual six-root multiset is invariant under r↦m−r (angles θ↦π−θ), a rotation by θ of this template can satisfy that invariance only when 2θ≡π modulo 2π. The rotation is therefore π/2 or 3π/2. Two template terms differ by a primitive thirtieth root, forcing 30|6n and thus 5|n. As n is even, n=10q for an integer q. Reading off the three terms in the right semicircle gives (-9q,3q,5q) or (-5q,-3q,9q); they satisfy the range, parity and pairwise bounds, are disjoint from the other two cases, and give six orders each. They are genuine zeros because the template is the four nonidentity fifth roots summing to -1 plus two conjugate sixth roots summing to 1. There are 12 exceptional ordered triples precisely when 10|n.

## Sum

Multiply by the orientation multiplicity k:
$$
k\left((n+1)^3-6-(3n+1)-6(n-2)-12\mathbf 1_{10\mid n}\right)
=\frac{n^4+3n^3-6n^2+6n}{2}-6n\mathbf 1_{10\mid n}.
$$
The exact integer script builds each chord from its endpoint indices, tests segment crossings by cyclic interlacing with shared endpoints admitted, and detects concurrency by integer reduction modulo the cyclotomic polynomial, not by a floating-point tolerance.

### Verification boundary

The theorem formalizes triangles as literal vertex sets in the constructed ordered Cauchy-completion plane. Equal squared side lengths and distinct vertices specify equilateral triangles. Endpoint containment on a polygon chord is equivalent, by segment convexity, to containment of the whole side. Each vertex set appears exactly once in the resulting list.
