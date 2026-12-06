# Excluding the degree-49/50 order-320 spectrum

Consider the row at order 320 with 84 vertices of degree 50, 236 of degree 49, and roots \(8,40,52\) of respective multiplicities \(4,54,261\) (in addition to the simple zero root). The [all-star reduction](../2026-12-06-order-320-all-star-bases/PROOF.md) shows that every high component has a star line base. By the high-host bounds and mixed parity, the star sizes are odd and between 15 and 23. The sizes sum to 84, so their number is even, and two or six are impossible. Thus there are exactly four stars, with sizes \(w_1,\dots,w_4\) in the five profiles of the replay.

Use \(Q=52I-L\) as a Gram matrix, and let \(r_i(v)\) be the number of high neighbors of low \(v\) in star \(i\). The high \(Q\)-vectors of the star have Gram \(I+J\), so a low's squared projection onto their span is
\[
r_i(v)-\frac{r_i(v)^2}{w_i+1}.
\]
The other star spans are orthogonal. Since the full low norm square is three, for each \(w=w_i\) the interior sizes \(4\le r\le w-3\) are prohibited. Indeed the local expression is at least three throughout that interval, with equality only at the end sizes \(4,12\) when \(w=15\). Even in those equality cases the residual center forces additional squared norm: the center product in that component is \(r/(w+1)\ne1\), and the center square outside it is positive. Thus each active size is light (\(1,2,3\)) or heavy (at least \(w-2\)).

A single low has at most three light hits summed over all stars. Four light hits would require one of the subpatterns \(3+1\), \(2+2\), \(2+1+1\) or \(1+1+1+1\) on distinct orthogonal star spans. Since every denominator \(w_i+1\) is at least 16, any of these already costs more than three in squared norm. Heavy incidences cannot decrease the local norm costs.

For a star of size \(w\), define the weight
\[
g_w(r)=r-\frac{r(r-1)}{w-3}.
\]
For a heavy mask \(g_w(r)\le0\), and for a light mask \(g_w(r)\le r\). Thus a low contributes at most three in total weighted incidence to all four stars, and the total weighted incidence is at most \(3\cdot236=708\).

For a fixed star, the high mixed degree is \(51-w\), so \(\sum_{\rm low}r(v)=w(51-w)\). By the exact high-pair Cauchy bound of the [49/50 host ledger](../2026-12-06-order-320-two-a8-high-hosts/PROOF.md), two adjacent highs have codegree at most 38. Their own star contributes \(w-2\) common highs and there are no others in different high components. Hence their common-low count is at most \(40-w\). Summing over ordered high pairs gives
\[
\sum_{\rm low}r(v)(r(v)-1)\le w(w-1)(40-w).
\]
Therefore the weighted incidence in the four stars is at least
\[
\sum_i \left[w_i(51-w_i)-\frac{w_i(w_i-1)(40-w_i)}{w_i-3}\right].
\]
This lower bound exceeds 708 in each of the five profiles (its minimum is \(3721/5\)). The contradiction excludes the spectrum. No other order-320 spectrum is decided by this proof.
