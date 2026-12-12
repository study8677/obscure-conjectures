# Regular pentagons formed by the chords of a regular polygon

**Theorem.** For every positive integer $n$, draw the sides and diagonals of a regular $5n$-gon. Count distinct regular pentagons each of whose five sides is contained in one of these closed segments. The count is:

| Condition on n | Count |
| --- | ---: |
| Odd | n(3n+1)/2 |
| n ≡ 2 or 4 (mod 6) | 4n² |
| n ≡ 6 (mod 12) | 4n² + 25n |
| n ≡ 0 (mod 12) | 4n² + 45n |

This proves the formula in [OEIS A401089](https://oeis.org/A401089), attributed to Pietro Tiaraju Giavarina dos Santos. See [source and scope](SOURCE_CHECK.md).

## 1. Closed chords and unique support coordinates

Write $M=5n$, $N=2M$, $z=\exp(2\pi i/N)$ and $w=z^{2n}$. A similarity sends the outer polygon to the vertices $z^{2j}$, $0\le j<M$, without changing the count.

**Chord parametrization.** A chord joining $z^{2i}$ and $z^{2j}$, $0\le i<j<M$, has two opposite unit normals. One is $z^{i+j}$, because rotating the endpoints by multiplication with $z^{-(i+j)}$ yields $z^{\pm(j-i)}$. The other is obtained by adding $M$ to the exponent of the normal and replacing $e=j-i$ by $M-e$; the endpoints are then exchanged modulo $2M$. Thus for an oriented unit normal $z^t$ its segment has endpoints $z^{t\pm e}$, where $1\le e<M$ and $e\equiv t\pmod 2$. Conversely those data give distinct outer vertices, and the line has signed offset $h=\cos(2\pi e/N)$. Since cosine is strictly decreasing on $[0,\pi]$, an oriented line determines $e$ uniquely. This also works for diameters: they have two opposite normals and zero signed offset, with a unique $e=M/2$ for each admissible orientation.

**Five supports.** The outward normals of a regular pentagon are spaced by $2\pi/5$. When its sides are on chords, a unique $t\in\{0,\dots,2n-1\}$ anchors them as $z^tw^k$ for $0\le k<5$, in counterclockwise order. Write $h_k=\cos(2\pi e_k/N)$. In coordinates rotated by $z^{-t}$, the supporting lines have equations
$$
\operatorname{Re}(xw^{-k})=h_k.
$$
For a center $c$ and inradius $\rho>0$ the right-hand side equals $\rho+\operatorname{Re}(cw^{-k})$. The geometric sum $\sum_{k=0}^4w^{jk}$ is 5 for $j\equiv0\pmod5$ and zero otherwise. It shows that the necessary and sufficient equations on the five real numbers are
$$
\sum_{k=0}^4w^{2k}h_k=0,\qquad \rho=\frac15\sum_{k=0}^4h_k>0.
$$
Indeed the $j=2,3$ Fourier coefficients vanish by the equation and conjugation. The $j=0,1,4$ coefficients are recovered from $\rho$ and $c=\frac25\sum_k w^k h_k$, by expanding the inverse sum and using the same geometric-sum identity. The consecutive line intersections are then the points
$$
x_k=c+\frac{\rho}{1+\operatorname{Re}(w)}(w^k+w^{k+1}).
$$
The displayed point projects to $h_k,h_{k+1}$ on the two stated normals, and has strictly smaller projections than the other three supports: those projections relative to the center have numerators which are sums of two consecutive members of $(1,\cos(2\pi/5),\cos(4\pi/5),\cos(4\pi/5),\cos(2\pi/5))$, and only the two sums containing 1 reach $1+\cos(2\pi/5)$. Because $w\ne-1$ and $\rho>0$, the five points form a nondegenerate regular pentagon, uniquely determined. Conversely a regular pentagon has these support equations. Its vertex set uniquely determines the convex hull and hence its outward sides and support data. Thus the parametrization cannot count different labellings of the same pentagon.

**Finite segments.** Two consecutive chord lines meet in a unique point because their angle is $\theta=2\pi/5$. On either line, its chord segment equals its intersection with the closed unit disk. Hence the crossing belongs to both segments if and only if it belongs to the first one's segment. With $\alpha=\pi e/M$, $\beta=\pi f/M$, project the endpoints of the first chord onto the second normal. Its segment projects monotonically because the two chord lines are not parallel, and the target projection is $\cos\beta$. The endpoint values are $\cos(\alpha-\theta)$ and $\cos(\alpha+\theta)$; their difference is $2\sin\alpha\sin\theta>0$. Folding their arguments into $[0,\pi]$ gives the conditions
$$
|\alpha-\theta|\le\beta\le\min(\alpha+\theta,2\pi-\alpha-\theta).
$$
Equivalently $|e-f|\le 2n$ and $2n\le e+f\le 8n$. Apply this to all five consecutive pairs. The two ends of each reconstructed pentagon edge now lie on its assigned chord; convexity of the segment puts the entire edge there. Non-strict inequalities retain all permitted contacts with the boundary.

For constant tuples these inequalities and the positive mean reduce to $n\le e<5n/2$. There are $\lceil 3n/2\rceil$ such integers and exactly $n$ allowed anchors $t$ for each (the ones of parity $e$), so there are $n\lceil 3n/2\rceil$ concentric pentagons.

## 2. Split the root relation

The equation is Σ_k(z^(4nk+e_k)+z^(4nk−e_k))=0. Partition its ten terms into minimal vanishing submultisets. In each, Mann’s theorem bounds the ratio orders by 210. Here is the algebra needed for that bound.

The monic cyclotomic polynomial Φ_m is the product of X−ξ over all primitive m-th roots ξ. It has integer coefficients by induction in X^m−1=∏_{d|m}Φ_d and monic division. To see it is irreducible, let f be the monic irreducible factor containing a primitive root ξ, and take a prime p not dividing m. If ξ^p is in a different monic factor g, then f divides g(X^p) over the integers, by the minimal polynomial and monic division. Modulo p, g(X^p) reduces to g(X)^p. Thus the reductions of f and g have a nonconstant common factor: any irreducible factor of the monic reduction of f must divide the reduction of g. This would give a repeated factor of X^m−1 modulo p, impossible since its derivative mX^(m−1) is coprime to it. Therefore ξ^p is also in f. Repeat for each prime factor of every positive exponent coprime to m, so f contains every primitive root. The degree is consequently φ(m); the same argument also shows that equality evaluated at a primitive m-th root is equivalent to zero polynomial remainder modulo Φ_m, for every rational-coefficient polynomial.

For the bound with L terms, rotate a minimal relation to contain 1 and let m be the lcm of its root orders. If p^a divides m exactly with a≥2, group exponents of the p-power component mod p. The extension Q(ζ_m)/Q(ζ_{m/p}) has degree p, so the p-power generator has minimal polynomial of degree p over the smaller field. The coefficients of the p buckets are in that smaller field because the p-th power of the generator and all prime-to-p factors lie there. Thus every bucket vanishes. Minimality and the term 1 force only bucket zero to be occupied, contradicting the lcm. If a=1, the degree is p−1, and 1+X+⋯+X^(p−1) annihilates the p-th root, so it is the minimal polynomial of that root over the smaller field. The p bucket coefficients are all equal. For p>L at least one bucket is empty, and the same contradiction follows. These field degrees follow from cyclotomic irreducibility and φ. Hence m is squarefree with prime factors at most L. [Mann](https://doi.org/10.1112/S0025579300005210) · [Poonen–Rubinstein, Lemma 1](https://math.mit.edu/~poonen/papers/ngon.pdf#page=7)

For L=10, the orders divide 2·3·5·7=210. If two terms have exponents u and v, their ratio has order dividing 210 exactly when N divides 210(u−v), or N/gcd(N,210) divides u−v. This quotient is q₀=n/gcd(n,21). Every minimal block thus lies in a single exponent residue mod q₀, so the entire sum in each such residue vanishes separately. In fact it splits mod q=n/D for D=gcd(n,3). To remove 7 when 7|n, normalize a q₀ residue R by dividing by z^R, then split roots into a 7-part and a complementary part in μ_{10D}. If R and −R differ, there are at most five terms in the class, so the same minimal-block bound excludes 7 from their ratios. Its 7-buckets separately vanish. If R=−R, two terms at index k are normalized factors η and β/η with β=z^(−2R), both weighted by w^(2k). Their 7-labels pair by the involution j↦b−j on F7, with one fixed label and three paired orbits. The coefficients of the seven 7-buckets must all be equal over Q(μ_{10D}), by cyclotomic degree six. A nonzero common coefficient implies all labels are occupied. There are at most ten terms, the fixed bucket has even size at least two, and the paired buckets have equal sizes. Thus at least two paired orbits have singleton buckets on both sides. Each such singleton pair comes from one index k, and its two coefficient roots multiply to β_base·w^(4k). Equality of all coefficients implies equal products for two different k, impossible. So each 7-bucket vanishes. The 7-label records the normalized exponent mod 7, refining q₀ to 7q₀=q.

## 3. Classify a pair of non-self-negative residues

For a distinct pair R,−R mod q choose signed exponents so each selected root has residue R, and write it as λξ_k w^(m_k), ξ_k∈μ_{2D} and λ=z^R. The vanishing relations in R and −R yield μ5 bucket labels U_k=2k+m_k and V_k=2k−m_k with coefficients ξ_k and ξ_k⁻¹ respectively. In each equation the five bucket coefficients are equal in Q(μ_{2D}), by degree four. With an empty bucket every occupied bucket must sum to zero and so needs at least two terms. Distinct k cannot share both U and V, since U_k+V_k=4k.

Sizes 1, 2, 3 are impossible. In either equation they require all terms in one bucket or a singleton, and a common single bucket in both equations is impossible. With four indices the U buckets must form two pairs and so must the V buckets. One bucket of size four would force four singletons in the other equation. The pairings differ and form a 4-cycle. Cancellation implies all ξ_k are the same root times signs, two positive and two negative. When q is odd, the original common parity of the signed e_k makes the normalized exponents (±e_k−R)/q have fixed parity, so their μ2 component cannot differ and the size-four case is impossible. With size four the fifth index must be in a self-negative class, where its two terms cancel and its offset is zero.

With five indices, if one equation has empty buckets, it has a bucket of size at least three. The other equation then has at least three occupied buckets. It must have all five because otherwise each occupied bucket needs two terms. Five singleton buckets force identical coefficients, making the first equation’s nonempty zero buckets impossible. Thus U and V are permutations and ξ_k is constant. Computing the difference and sum of the two permutation square-sums over F5 gives 8Σk m_k=0 and 2Σm_k²=0 (because Σk²=0); the permutation sums give Σm_k=0. Interpolate m(k)=A₀+A₁k+A₂k²+A₃k³+A₄k⁴ using the five Lagrange basis polynomials over F5. The sums of k^d over F5 are 0 for d=0,1,2,3,5 and −1 for d=4, as is seen by direct substitution. Therefore Σm_k=−A₄, then Σk m_k=−A₃, then Σm_k²=−A₂². It follows that m(k)=A₀+A₁k. For U and V to be permutations the slopes 2+A₁ and 2−A₁ must both be nonzero in F5, hence A₁=0,1,−1. The offsets are Re(λξw^(A₀+A₁k)); when A₁=0 they are constant and otherwise their sum is zero by the geometric sum.

## 4. Finish odd n

If all offsets are in self-negative residues and q is odd, each e_k is a multiple of q. Divide by q. The normalized roots are in μ_{10D} with common sign, so work in μ_{5D}. For D=3, group by μ3 component. The three coefficient sums over μ5 are equal and have cardinalities 2j,5−j,5−j, where j counts the indices with trivial μ3 component. Equality of two μ5 sums forces the cardinalities equal mod 5, because their coefficient-count vectors differ by a multiple of (1,1,1,1,1). Thus 2j≡5−j modulo 5, and because 0≤j≤5 one gets j=0 or 5. If j=0 the trivial bucket is empty and both other buckets vanish. Choose, at each k, the one signed exponent having μ3 component equal to a fixed primitive cube root. The resulting signed roots have a common μ3 component and can be written as λw^(m_k). Their inverses lie in the other μ3 bucket, so both U and V equations of Section 3 hold, on all five indices. The affine classification from that section applies: the offsets are constant or their sum is zero. If j=5, or D=1, there are only two possible cosine values. The root ±1 is excluded by 1≤e<M. A nontrivial subset of the five indices cannot make a sum of distinct fifth roots vanish. Thus if only two cosine values are available the Fourier relation forces a constant tuple. This completes the odd branch.


## 5. The generic translated family

Rotate the index of the zero offset to 3. Write the positives of the alternating 4-cycle as p,q and negatives as r,s. U pairs (p,r),(q,s) and V pairs (p,s),(q,r) give p+q=r+s mod 5 by summing the phase difference equations in the two matchings. The four indices {0,1,2,4} sum to 2 mod 5, so the sign classes are {0,1} and {2,4}. Absorb a global sign to make {0,1} positive. Reflecting k↦1−k if needed, U pairs (0,2),(1,4) and V pairs (0,4),(1,2). With m_0 absorbed into the common phase, U₀=U₂ gives m₂=−4≡1, V₀=V₄ gives m₄=8≡3, and U₁=U₄ gives m₁=6+m₄≡−1. These values also satisfy V₁=V₂, so the unique solution is (m₀,m₁,m₂,m₄)=(0,−1,1,3). Writing A=π/5 and the common phase as exp(iα), the signed cosines at indices 0,1,2,4 are cos α, cos(α−2A), −cos(α+2A), −cos(α+6A). Since 5A=π, they give the tuple (cos α,cos(2A−α),cos(3A−α),0,cos(A+α)). The two pairings give a vanishing Fourier relation for every α, even when this template also belongs to the all-self-negative case. The sum is 2(cos A+cos 2A)cos(α−A), by adding the 0–1 pair and the 2–4 pair with the cosine sum identity.

Set x=2α/A mod 20 and F(y)=min(y mod 20,20−(y mod 20)). The offset indices in units n/2 are (F(x),F(4−x),F(6−x),5,F(2+x)). Apply |a−b|≤4 and 4≤a+b≤16 to adjacent entries. On [0,10] the explicit folds and surviving values are:

| Range of x | Five folded entries | Surviving x |
| --- | --- | --- |
| [0,4] | x, 4−x, 6−x, 5, 2+x | [1,3] |
| [4,6] | x, x−4, 6−x, 5, 2+x | none |
| [6,8] | x, x−4, x−6, 5, 2+x | 7 |
| [8,10] | x, x−4, x−6, 5, 18−x | none |

In the first row the pair at positions 1–2 has sum 10−2x, requiring x≤3, while 4–0 has sum 2+2x, requiring x≥1. On [1,3] the five successive pair sums, in order starting with 0–1, are 4, 10−2x, 11−x, 7+x, 2+2x; the respective difference magnitudes are |2x−4|, 2, |1−x|, |3−x|, 2. They meet all the bounds. In the second row pair 1–2 has sum 2; in the third row pair 1–2 requires 2x−10≥4 and pair 3–4 requires 7+x≤16 and |3−x|≤4, hence x=7, where all five pairs pass by substitution. In the last row pair 4–0 has sum 18. Translation x↦x+10 complements each index in 10, preserving containment and negating the mean. The isolated x=7 and 17 have mean zero: at 7 the cosine in the mean has argument (7/2−1)A=π/2, and 17 is its complement. Thus the positive range is [1,3]. Reflection k↦1−k sends x to 4−x, so use 1≤x≤2.

Writing u=nx/2, the first folded entry at 0 equals x in [1,2]; hence its chord index is u and must be an integer. The five indices are strictly between 0 and 5n throughout this template. The template is (u,2n−u,3n−u,5n/2,n+u) for n/2≤u≤n and u≡n/2 mod 2. The parity condition follows by comparing its five indices. It has ten distinct dihedral tuples for interior u, since its unique minimum fixes an index and its two neighbors differ. At u=n/2 the two neighbors of the minimum are equal and the remaining two entries are equal, so reflection about the unique minimum fixes the tuple. At u=n the minimum occurs at the neighboring positions 0 and 1; reflection exchanging them fixes the tuple, and this is the only possible nonidentity symmetry. Neither endpoint is constant, so no nonidentity rotation of the five positions can fix it. Distinct u yield different minima. Write a=n/2 and u=a+2k with 0≤k≤⌊a/2⌋. If a is even, both endpoints occur and their weights sum to 10; the a/2−1 interior values contribute 10 each. If a is odd, only the lower endpoint occurs and the (a−1)/2 others contribute 10 each. In both cases the total is 5a for each of the n anchors of parity a, hence 5n²/2 overall. All such tuples have positive mean and satisfy the chord and containment conditions.

## 6. The finite exceptional offsets

For even n put b=n/(2D). Self-negative residues modulo q=2b are zero and b. Thus all-self-negative tuples have e_i=bℓ_i with 1≤ℓ_i<10D. If b is odd, ℓ parity is t parity. If b is even only even t is possible and ℓ parity is unrestricted. The remaining root equation lives at order L=20D. Adjacent checks rescale to |ℓ−ℓ′|≤4D and 4D≤ℓ+ℓ′≤16D. The involution ℓ↦10D−ℓ preserves parity and containment and negates each cosine, preserving the zero Fourier equation and negating the mean. Among contained nonconstant tuples with nonzero mean, exactly half count.

Exact positive nonconstant counts for ℓ even, odd, any respectively are D=1 (0,5,10) and D=3 (20,20,75). Corresponding zero-mean contained counts are (0,10,10) and (20,30,70). Deduplicate the generic family, which falls in the finite case exactly when b divides u. For odd b, u/b runs over odd values in [D,2D], with five tuples at the lower endpoint and ten at interior values, giving 5D per eligible orientation. For even b, u/b runs over all integers in that interval with both endpoints weighted five, giving 10D. Thus D=1 has no correction, and D=3 adds (20+20−15)n=25n for odd b and (75−30)n=45n for even b. The concentric and generic counts add to n·(3n/2)+5n²/2=4n². If 3 does not divide n the correction vanishes. If 3 divides even n, then n=6b, so b odd gives n≡6 modulo 12 and b even gives n≡0 modulo 12. Parity of b agrees with that of n/2.

## 7. Reproduce the exact table

The following complete Python enumeration proves the finite table. All vectors are ascending coefficient vectors of remainders modulo Φ_(20D); the polynomials shown can be obtained from X^m−1=∏_{d|m}Φ_d by successively dividing the proper divisors. Multiplication by X is a shift followed by the unique subtraction of the leading multiple of this monic polynomial. By the irreducibility proved in Section 2, equality of vectors is exactly equality at the primitive root. Every possible tuple occurs uniquely as a left pair and right triple; the dictionary join tests that their vector sum is zero. The next test checks all five consecutive inequalities and excludes constant tuples. The final vector has all five cosine terms with no Fourier weights and equals zero exactly when the mean vanishes. The complement involution of Section 6 bijects positive-mean with negative-mean tuples in each of the three domains, so half of the nonzero total is positive. This enumerates only the reduced orders 20 and 60, not a sample of the original unbounded claim.

```python
from collections import defaultdict
from itertools import product

def verify(D, parity):
    L = 20 * D
    polynomial = ([1,0,-1,0,1,0,-1,0,1] if D == 1 else
                  [1,0,1,0,0,0,-1,0,-1,0,-1,0,0,0,1,0,1])
    degree = len(polynomial) - 1
    powers = []
    current = [1] + [0] * (degree - 1)
    for _ in range(L):
        powers.append(tuple(current))
        shifted = [0] + current[:-1]
        leading = current[-1]
        current = [a - leading * c for a, c in zip(shifted, polynomial)]
    assert current == [1] + [0] * (degree - 1)
    domain = [e for e in range(1, 10*D)
              if parity is None or e % 2 == parity]
    def vectors(k, e):
        return tuple(a+b for a,b in zip(powers[(8*D*k+e) % L],
                                        powers[(8*D*k-e) % L]))
    values = [{e:vectors(k,e) for e in domain} for k in range(5)]
    left = defaultdict(list)
    for a,b in product(domain, repeat=2):
        left[tuple(x+y for x,y in zip(values[0][a], values[1][b]))].append((a,b))
    def fits(a, b):
        return abs(a-b) <= 4*D and 4*D <= a+b <= 16*D
    zero = nonzero = 0
    for c,d,e in product(domain, repeat=3):
        rhs = tuple(-x-y-z for x,y,z in zip(values[2][c], values[3][d], values[4][e]))
        for a,b in left.get(rhs, ()):
            t = (a,b,c,d,e)
            if len(set(t)) == 1 or not all(fits(t[i-1], t[i]) for i in range(5)):
                continue
            if any(map(sum, zip(*(values[0][v] for v in t)))):
                nonzero += 1
            else:
                zero += 1
    assert nonzero % 2 == 0
    return zero, nonzero // 2

for D in (1, 3):
    print(D, [verify(D, p) for p in (0, 1, None)])
```

Expected (zero, positive) pairs for D=1 are (0,0), (10,5), (10,10). For D=3 they are (20,20), (30,20), (70,75).



