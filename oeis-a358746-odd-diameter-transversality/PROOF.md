# Diameter circles of an odd regular polygon do not touch tangentially

**Theorem.** Let n ≥ 3 be odd. For each unordered pair of vertices of a regular n-gon, draw the circle with that pair as diameter endpoints. Any two distinct such circles are either disjoint or intersect transversely at each common point. Equivalently, the usual two-circle intersection discriminant is nonzero for every pair of distinct carriers.

This is a standalone result about the arrangement of [Scott R. Shannon’s A358746](https://oeis.org/A358746) ([primary entry, revision 33](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A358/A358746.seq)), also used in [A359009](https://oeis.org/A359009). It does **not** prove Shannon’s odd-order simplicity conjecture: three mutually transverse circles can still pass through the same point. For related results on the different, higher-multiplicity question, see [Mapika’s reduction and prime-order proof](https://github.com/lefttosolve2/open-math-agents/pull/127366). Mapika also used a characteristic-two specialization for [five-endpoint concurrence](https://github.com/Mapika/open-math-agents/blob/f49a67e1750ed3d0615726451a5cf5f2be7e0a97/research/odd-polygon-diameter-circles/all-five.md) and checked tangencies at specific orders in [the vertex-count computations](https://github.com/Mapika/open-math-agents/blob/f49a67e1750ed3d0615726451a5cf5f2be7e0a97/research/odd-polygon-diameter-circles/vertex-count.md). Those results are distinct from the assertion here. No general priority claim is made.

## 1. Geometry and the discriminant

Write a,b,c,d for the original unit-circumradius vertex coordinates, with a≠b and c≠d. Use doubled coordinates, so the centers are a+b and c+d and the squared radii are A=|a−b|² and B=|c−d|². Let W=|a+b−c−d|², Q=A+B−W, and Δ=4AB−Q². For a common point, let u,v be the two vectors from the circle centers to that point. Then u·u=A, v·v=B and |u−v|²=W. Consequently Q=2u·v and Δ=4 det(u,v)², by expanding the two-dimensional dot product and determinant. Since the tangent lines are perpendicular to these radii, parallel tangent lines are equivalent to Δ=0.

For distinct circles, Δ=0 also guarantees a common point. If W=0, then Δ=−(A−B)² and Δ=0 would make the circles equal. If W>0, put t=(W+A−B)/(2W), and choose the point at fraction t along the oriented line segment from the first center to the second, allowing t outside [0,1]. From Δ=0,
`(W+A−B)²−4WA=(A+B−W)²−4AB=0`.
Thus t²W=A and (t−1)²W=B, as required.

## 2. Reduction modulo two

Let ζ be a primitive n-th root of unity, and let S=ℤ[ζ]. It is generated as an additive group by 1,ζ,…,ζⁿ⁻¹. No relation of the form 1=2s holds in S. In fact, if it did, write s=∑ cⱼζʲ with integer coefficients and multiply 1=2s by each ζⁱ. Move the right sides to the left and reduce the exponents modulo n. This gives a homogeneous linear system on the n coordinates 1,ζ,…,ζⁿ⁻¹. The coefficient matrix is the identity modulo 2. Its determinant is therefore odd and nonzero, so the complex vector lies in its zero kernel, a contradiction to its first coordinate. In Lean this step uses fraction-free elimination: multiply every remaining row by the first odd pivot and subtract its first-column coefficient times the first row, leaving a smaller matrix still congruent to the identity modulo two.

Thus S/2S is nonzero. If u is a nonidentity n-th root of unity, then ∑ⱼ₌₀ⁿ⁻¹uʲ=0 in S since multiplying by u−1 gives uⁿ−1=0 in ℂ. Each term uʲ differs from 1 by a multiple of u−1 in S, so the sum has the form n+(u−1)h. As n is odd it becomes 1+(u−1)h=0 in S/2S. Therefore u−1 is a unit in S/2S. The difference of two distinct n-th roots is a root times such a difference from 1, hence is also a unit. In characteristic two their sum is the same as their difference and is likewise a unit.

Write primes for the complex conjugates of a,b,c,d. Because they are on the unit circle, a′=a⁻¹, and likewise for b,c,d. Reducing the squared-distance formula modulo 2 gives
```
Q = (a+b)(c′+d′)+(c+d)(a′+b′)       in S/2S,
abcd·Q = (a+b)(c+d)(ab+cd)          in S/2S.
```
Indeed, before reduction the first line differs from Q by twice `ab′+ba′+cd′+dc′`; the second then follows by substituting the inverses and clearing denominators, which are units. If Δ=0 then Q²=4AB, so the square of the displayed product vanishes in S/2S. The first two factors are units, and if ab≠cd the third is a unit as well, since both products are n-th roots. A square of a unit cannot vanish in a nonzero ring. It follows that **ab=cd**.

## 3. Equal products are impossible at a tangency

Squaring permutes the group of odd-order roots. Choose an n-th root v satisfying v²=ab=cd and rotate by v⁻¹; the new endpoint pairs are {a₀, conjugate(a₀)} and {c₀, conjugate(c₀)}. This follows because both rotated products are 1 and all coordinates retain norm one. A rotation preserves distinctness of the circles and their discriminant.

The resulting centers in doubled coordinates are (2Re a₀,0) and (2Re c₀,0). If their real coordinates agree, unit norm gives |Im a₀|=|Im c₀|. The two unordered pairs, hence the circles, would be equal. Otherwise, at a tangency the two radius vectors are parallel; taking their determinant shows that twice the nonzero difference of the center coordinates times the height of the point is zero. The point is therefore on the real axis. At a real coordinate x the first circle condition becomes (x−2Re a₀)²=4(Im a₀)², and the second has the same form with c₀. In each pair choose the root whose imaginary part gives the corresponding sign. This yields roots a₁,c₁ with the same sum of real and imaginary parts, each sum equal to x/2.

Two unit points with equal coordinate sum have equal coordinate products because their squared norms are both 1. Their coordinates are consequently the two roots of the same quadratic. The points are identical or have swapped coordinates. If swapped, the complex product a₁c₁ is i: its real part is zero and its imaginary part is the sum of the squares of the two coordinates, which is one. This is impossible in a group of odd order. If identical, the original normalized pairs are the same, again contrary to distinctness. This eliminates tangency in all cases.

## Formal and independent scope

`Polygon.odd_carriers_transverse` proves the determinant statement for all odd n and all common points of actual chord circles. `Polygon.odd_carriers_gap_ne` proves the equivalent unconditional discriminant statement. The unit powers of a faithful rotation generator are the vertices of the Lean `Polygon` model. The parity argument works directly with twice an integer span of the exact roots, without taking any cyclotomic theorem as a Lean axiom. In the ordinary complex plane, a primitive n-th root supplies that model. The independent script instead uses integer polynomial reduction modulo Φₙ for finitely many orders; it is not a proof for all orders.
