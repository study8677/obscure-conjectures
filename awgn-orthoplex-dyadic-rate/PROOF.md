# A finite-SNR upper bound in the intermediate orthoplex range

Let \(n\ge4\), \(3\le k\le n-1\), \(g=n-k\), \(M=2k+g\),
\(T=4k(k-1)\), and \(s=n\gamma/4\). The parameters are fixed except
\(\gamma>0\). Put \(N=256g+16\). For \(s\ge2^N\), let \(m\) be the
integer such that \(2^m\le s<2^{m+1}\). We prove
\[
 V_\gamma(M,n)\;\le\;
 T+\frac{512gTm^2+2M^2}{s}.
\]
Here \(V_\gamma\) is the optimized ordered soft-packing energy in
[Eq. (30)](https://arxiv.org/html/2608.25805v1#S3.SS2).
This gives an excess of order \((\log s)^2/s\) **from above**.
It does not bound \(|V_\gamma-T|\) or establish a matching lower rate.

## Packing offset

The optimal maximum correlation is zero. Take \(M\le2n\) distinct
signed coordinate vectors to obtain maximum correlation at most zero.
For the other direction, if all distinct-pair inner products were
strictly negative, the \(M\)-point Gram matrix \(G\) would be positive
semidefinite with negative off-diagonal entries. For any \(x\in\ker G\),
the vector \(|x|\) obtained by coordinatewise absolute values has
\(|x|^{\mathsf T}G|x|\le x^{\mathsf T}Gx=0\), so \(|x|\in\ker G\).
If \(x\ne0\), a zero coordinate of \(|x|\) would contradict the
corresponding row equation of \(G|x|=0\), since every off-diagonal entry
in that row is negative and some other coordinate is positive.
Consequently any nonzero null vector has no zero coordinate. Two
linearly independent null vectors would combine to have one zero
coordinate and not be the zero vector. Thus \(\dim\ker G\le1\),
requiring rank at least \(M-1>n\), impossible. This proves the offset
is zero, so the applicable exponential is \(e^{s\langle x_i,x_j\rangle}\).

## Dyadic parameter and unit code

The dyadic bracket exists and is unique by monotonicity and
unboundedness of \(2^m\), and \(m\ge N\). Use the rational parameter
\(a=4m/2^m\). For integers \(m\ge10\), induction gives \(2^m\ge m^3\):
it holds at 10, and \((m+1)^3=m^3+3m^2+3m+1\le2m^3\) for \(m\ge4\),
since \(3m+1\le m^2\) and \(4m^2\le m^3\). It follows that
\(a\le4/m^2\le1/64\) and \(ga\le4g/m^2\le1/16\), using \(m\ge N\).
With \(z=4gs a^2\), \(s<2^{m+1}\) gives \(z\le128g/m\le1/2\).

Split the coordinate basis into \(k\) axes \(e_i\) and \(g\) tail
coordinates \(t_j\), put \(u=\sum_j t_j\), \(p=ga^2\), and
\(f=(g-1)a^2\). Our points are
\[
 x_i^\pm=\frac{\pm(1-p)e_i-2au}{1+p},
 \qquad y_j=\frac{(1-f)t_j-2a(u-t_j)}{1+f}.
\]
Their squared numerator norms are \((1-p)^2+4p=(1+p)^2\)
and \((1-f)^2+4f=(1+f)^2\). They are distinct: \(p,f\le1/1024\)
make each axial sign nonzero, and the unique positive coordinate
of each tail point determines its label.

## Pair bounds and summation

The \(T=4k(k-1)\) ordered pairs between different axes have inner
product \(4p/(1+p)^2\in[0,4ga^2]\). Opposite signs on the same
axis have inner product \((-1+6p-p^2)/(1+p)^2\le-1/2\le-a/2\);
the first inequality follows from \(-1+14p-p^2<0\).
For a mixed axis and tail pair the inner product is
\[
 \frac{-2a(1-f)+4(g-1)a^2}{(1+p)(1+f)}.
\]
Its numerator divided by \(a\) is at most
\(-2+2/1024+1/4<-1\), and its positive denominator is below 2.
Thus it is at most \(-a/2\). A distinct tail pair has inner product
\[
 \frac{-4a(1-f)+4(g-2)a^2}{(1+f)^2},
\]
with the corresponding numerator bound \(-4+4/1024+1/4<-1\)
after dividing by \(a\), and denominator below 2. It likewise
has inner product at most \(-a/2\). That pair class is empty
when \(g=1\).

For a leading exponent \(t\in[0,z]\) we have \(e^t\le1+2t\).
In fact \((1-t)e^t\le1\) follows by comparing the exponential
series with the geometric series, and
\((1-t)(1+2t)=1+t-2t^2\ge1\) for \(0\le t\le1/2\).
Each other exponent is at most \(-sa/2\le-2m\). If \(c\ge2m\),
the \(m\)-th exponential coefficient \(c^m/m!\) is at least
\(2^m\), because \(m!\le m^m\). Hence \(e^{-c}\le2^{-m}\).
Summing over all pairs gives an upper bound \((1+2z)T+M^2/2^m\).
Finally \(sa\le8m\) yields
\(2z=8g(sa)^2/s\le512g m^2/s\), and \(s<2^{m+1}\) gives
\(M^2/2^m\le2M^2/s\). Minimization cannot exceed the value
of the explicit code, proving the stated bound.

The Lean theorem
[paper_soft_minimum_dyadic_upper](lean/AWGNDyadicUpperPaper.lean)
has this scale and the same constants. The companion
[paper_normalized_ml_dyadic_upper](lean/AWGNDyadicUpperPaper.lean)
applies the given Eq. (34) comparison and adds \(C/(n\gamma)\)
on the tail on which the comparison is valid. No matching lower
bound is inferred from a one-sided estimate.
