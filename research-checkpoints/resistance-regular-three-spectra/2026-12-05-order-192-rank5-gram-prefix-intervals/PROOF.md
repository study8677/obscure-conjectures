# Exact prefix ranges for Gram profile generation

Consider an invertible positive-definite Gram matrix (G) of the basis.
A candidate profile (w) for a row of squared norm (q) must satisfy
(w^{mathsf T}G^{-1}w=q). For any leading block (G_k) and profile
prefix (w_k), it follows that (w_k^{mathsf T}G_k^{-1}w_kle q).
Indeed, write (z=G^{-1}w) and let (p) equal (G_k^{-1}w_k) in the
first (k) coordinates and zero elsewhere. Then
(p^{mathsf T}Gp=z^{mathsf T}Gp=w_k^{mathsf T}G_k^{-1}w_k).
The difference from (q=z^{mathsf T}Gz) equals
((z-p)^{mathsf T}G(z-p)), which is nonnegative.

For the next profile coordinate (x), multiply its prefix inequality
by the positive determinant of (G_{k+1}). In terms of the integer
adjugate of that block it has the form (a x^2+2b x+cle0),
where (a>0). If the discriminant (D=b^2-ac) is negative, there is
no such integer (x). Otherwise, with (s=lfloorsqrt Dfloor),
the inequality is equivalent to
[
-sle ax+ble s.
]
This follows by multiplying by (a>0), completing the square, and
using that (ax+b) is an integer. Thus the exact inclusive interval
is ([lceil(-s-b)/aceil,lfloor(s-b)/afloor]).
Intersect it with the earlier coordinate interval; then apply the
original congruence and all original acceptance tests. For the final
coordinate retain the original equality test and root order.

This omits only prefixes that cannot extend to a full row of squared
norm (q). All old accepted choices survive; the optimized program
still applies the old final acceptance tests. Both programs enumerate
the surviving prefixes in the same increasing order and the two
possible final roots in the same order. Their accepted row streams
and therefore original indexes agree.

The optimized path is restricted to the order-192 rank-five case.
All Gram and profile entries have absolute value at most 8. Each
adjugate entry is a determinant of order at most four and has absolute
value at most (16^4) by Hadamard's bound. Each principal determinant
is at most (8^5) by positive definiteness and the diagonal bound.
Thus (|b|le4cdot16^4cdot8),
(|c|le16cdot16^4cdot 8^2+8cdot8^5), and
(|D|le |b|^2+16^4|c|<2^{45}). In particular the new range arithmetic
and its exact integer-square corrections fit in signed 64-bit
integers. No floating threshold is used.
