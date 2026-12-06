# Pairwise projection bounds on high equality classes

Use the [odd-star reduction](../2026-12-06-order-320-37-38-a4-only-odd-stars/PROOF.md) in the 320-vertex degree-37/38 candidate. The matrix \(P=(L-32I)(L-40I)-4J\) is a positive semidefinite Gram of rank six, with diagonal 22 on highs and 18 on lows. Let \(Q=40I-L\). Then \(QP=36P\). For distinct \(P\)-classes choose representatives \(i,j\) in a star of size \(w\le23\), so \(P_{ij}=21-e\) for integer \(e\ge0\). Put \(a_i=P_{\ell i},a_j=P_{\ell j}\) for a low \(\ell\).

The high \(Q\)-block on this star is \(I+J\), with no off-block high entries. Applying \(QP=36P\) to the difference of the two \(P\)-columns and subtracting the rows of \(i\) and \(j\) therefore yields
\[
\sum_{\ell\in N_L(i)\setminus N_L(j)}(a_i-a_j)
+\sum_{\ell\in N_L(j)\setminus N_L(i)}(a_j-a_i)
=35\,(P_{ii}+P_{jj}-2P_{ij})=70(1+e).
\]
Indeed the row difference of the \(I+J\) block contributes one copy of \(P_{ii}+P_{jj}-2P_{ij}\), and common low neighbors cancel. Both mismatch sets have size \(8+e\): the mixed degree is \(39-w\), and the common low count is \(P_{ij}+8-(w-2)=31-w-e\).

The integral difference at a mismatch is at most \(\lfloor\sqrt{36(1+e)}\rfloor\) by Cauchy against the difference of the two high \(P\)-vectors. It is also at most 22: the incident product is at most 19 by Cauchy, and the nonincident product is at least \(-3\), since its codegree is \(a+4\) and includes the other high. The two class budgets \(s_i+2w-29\) and \(s_j+2w-29\) for weighted excess imply \((s_i+s_j)e\le (s_i+s_j)+4w-58\), so \(e\le18\). For every \(2\le e\le18\) the replay checks
\[
2(8+e)\min(22,\lfloor\sqrt{36(1+e)}\rfloor)<70(1+e),
\]
contradicting the exact identity. Thus \(e\) is either zero or one.

If \(e=1\) the cap on each signed difference is eight and there are nine lows in each direction. Since \(9(7+8)<140\), at least one low in each direction has signed difference eight. For such a low with hit product \(a\), its projections onto the sum and difference of the two high \(P\)-vectors are orthogonal and cost
\[
\frac{8^2}{2(22-20)}+\frac{(2a-8)^2}{2(22+20)}\le18.
\]
If \(a\ge11\) the left side exceeds 18, so a hit of this kind spends at least nine extra deficit units, \(19-a\ge9\). Writing \(t_i=\sum_{j\ne i}s_j e_{ij}\) for class \(i\), its mixed extra budget per high is \(s_i+2w-29-t_i\). Each end of this unit edge must therefore satisfy \(t_i\le s_i+2w-38\). Since \(t_i\ge s_j\) and \(t_j\ge s_i\), adding proves \(2w-38\ge0\). In particular no unit edge exists when \(w=15\) or 17; the class Gram there is exactly \(I+21J\), of rank equal to the number of classes. If \(w=19\), equality forces \(s_i=s_j\), \(t_i=s_j\), and \(t_j=s_i\); no further unit edge touches either endpoint.

The case \(e=0\) can also be excluded when \(w\le19\). At a mismatch let \(a\) be the hit product, and let \(d\) be its signed difference from the non-hit product. Then \(a+d\le21\). For \(d\le2\) this follows from \(a\le19\). Otherwise \(d\in\{3,4,5,6\}\) and if \(a\ge22-d\), the projection onto the high difference and sum would give
\[
18\ \ge\ \frac{d^2}{2}+\frac{(2a-d)^2}{86}
\ \ge\ \frac{d^2}{2}+\frac{(44-3d)^2}{86}>18.
\]
Here \(44-3d>0\), and the four strict integer checks are in the replay. Thus each mismatch satisfies \(d\le2+(19-a)\). There are 16 mismatch lows altogether, and their extra incident costs are at most \(b_i+b_j\le s_i+s_j+2(2w-29)\le w+2(2w-29)\). The exact difference sum is therefore at most \(5w-26\le69\), contradicting 70.

In particular **a size-fifteen or size-seventeen star, if realized, consists of a single \(P\)-equality class**. A size-nineteen star also has only one: every distinct pair would have to be a unit edge, but the unit edges form a matching of equal-sized classes. This permits at most two classes, and two equal-sized classes cannot have odd total size nineteen.

## Excluding the single-class cases

Assume the star has size \(w\in\{15,17,19\}\) and one class, as just proved. Let \(k=39-w\) be the mixed degree per high. Its extra deficit budget is \(b=3w-29\) per high. A low with \(r>0\) hits in the star has common integral product \(a\) to that class, with \(19-b\le a\le19\). If \(r<w\), a non-hit high has codegree \(a+4\) including all \(r\) hits, which implies \(a\ge r-4\). For \(r=w\), an incident codegree \(a+7\) contains at least \(r-1\) highs, so \(a\ge r-8\ge-4\). At a hit, its codegree is at most \(r-1+k-1\) and hence \(a\le r+k-9\). These are the exact bounds used by the enumerator.

In the \(Q\) frame, project onto the center, onto the least-root class anchor, and onto the middle-root class mean and within-class contrasts as in the [single-class projection proof](../2026-12-06-order-320-37-38-a4-class-cap-eleven/PROOF.md) with \(s=w\), \(t=0\). The center costs \(1/8\); the least-root projection costs \(q=a^2/(28\cdot22)\le18/28\). With \(D=7/8+1/w-22/28\) the middle-root cost is
\[
m=r-r^2/w+(r/w-a/28-1/8)^2/D\ \le\ 3-1/8-18/28.
\]
For each type \((r,a)\), the population cap is \(248\binom{w}{r}\) if \(p=q+m+1/8\le1\), and \(\min(248,\lfloor2/(p-1)\rfloor)\binom wr\) otherwise, by summing the low vectors that have a common labeled projection. The exact checker enumerates all types with these two norm bounds.

For their nonnegative populations \(x\), the three exact incidence sums are \(\sum rx=wk\), \(\sum r(r-1)x=w(w-1)(32-w)\), and \(\sum rax=w(35\cdot22-22w)\), respectively by mixed degree, identical high codegree 30, and \(QP=36P\) on the star. The upper bounds are \(\sum r(19-a)x\le wb\) and \(\sum x\le248\). Each stored integer vector combines the three equalities and two upper bounds (nonnegative last two multipliers). The exact minimum of its resulting linear left side over the population box exceeds the right side, a contradiction for each of the three sizes.

## Consequence

The [no-eleven](../2026-12-06-order-320-no-eleven-star/PROOF.md) and [no-thirteen](../2026-12-06-order-320-37-38-a4-no-thirteen-star/PROOF.md) reductions require exactly four odd star sizes between 15 and 23 summing to 72. The exclusions just proved leave sizes 21 and 23 only; even four of size 21 exceed 72. This contradiction excludes the order-320 degree-37/38 spectrum. Combined with the earlier exclusions of the other order-320 candidate spectra, this closes order 320 for the three-positive-Laplacian-eigenvalue search, not the unrestricted problem.
