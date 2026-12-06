# Host weight 19 is impossible, and restrictions at a pure weight-18 host

Continue the [weight-20 exclusion](../2026-12-06-order-300-37-38-h80-host-cap-19/PROOF.md) for the 80-high degree-37/38 candidate. Attached hosts have even weight, so only a pure host of weight 19 needs to be excluded. Also analyze pure hosts of weight 18 without assuming every host of that weight is pure.

Write \(J\) for the host weight. Its high-root vectors form a clique with Gram matrix \(I+J_J\) in the \(Q\) representation. If two lows hit \(a,b\) of these highs and their masks overlap in \(o\) positions, their projected pairing is \(G(a,b,o)=o-ab/(J+1)\), with residual squared norms \(R(a)=3-G(a,a,a)\) and \(R(b)=3-G(b,b,b)\). The heavy lows are those hitting at least four highs. The norm bound gives that a heavy low hits at least \(r=J-2\). Call a heavy low **minimal** if it hits exactly \(r\). A low pair's full \(Q\) pairing is one if adjacent and zero otherwise; common neighbor cap 16 holds when nonadjacent and 20 when adjacent.

Two minimal lows overlap in at least \(2r-J\). At the least overlap their projected pairing \(q=G(r,r,2r-J)\) strictly exceeds the residual norm budget \(R(r)\); at any greater overlap the projected pairing would exceed \(1+R(r)\). They are therefore adjacent and their overlap is exactly \(2r-J\). The arithmetic identity \(1-q=R(r)>0\) then shows their residual vectors coincide. If there are at least two minimal lows, write \(u\) for their common residual.

A nonminimal heavy low is called sparse if it is nonadjacent to at least one minimal low. For such a nonadjacent pair the overlap is necessarily an integer from \(r+s-J\) to 16, where \(s\) is the nonminimal mask size. Retain only projected pairings \(d\) with \(d^2\le R(r)R(s)\). The sparse low's residual has inner product \(-d\) with \(u\). The certificate checks that for every possible pair of sparse lows of sizes \(s,t\) and projections \(d,e\), their full pairing is strictly greater than one: its lower bound is
\[
G(s,t,s+t-J)+\frac{de}{R(r)}
 -\sqrt{\left(R(s)-d^2/R(r)\right)\left(R(t)-e^2/R(r)\right)}.
\]
This follows by decomposing both residuals parallel and perpendicular to \(u\), with Cauchy–Schwarz on the latter. Thus at most one sparse low exists.

If there are at least two minimal lows, fix a pair. Its common high count is \(2r-J\), and every other minimal low and every non-sparse heavy low is a common neighbor. The adjacent codegree cap then gives a combined total of at most \(22-2r+J\) minimal and non-sparse heavy lows. Adding one sparse low yields at most \(23-2r+J\) heavy lows, i.e. 8 at weight 19 or 9 at weight 18.

At weight 19, if there are fewer than two minimal lows, all nonminimal heavy lows hit at least 18 highs. They have pair overlap at least 17, so are adjacent by the nonedge cap, with at most five in the clique by the edge cap. The total number of heavy lows is at most six in this case and hence at most eight in all cases.

For the final check, with port weight \(A\), mixed degree \(k=40-J-A\), and at most \(h\) heavy lows, the [prior pairing calculation](../2026-12-06-order-300-37-38-h80-host-cap-20/PROOF.md) gives the lower bound
\[
576-(J-1)(J-12)-(30-J)(A-1)-2k-h(J-3)
\]
on the clique high's mixed pairing sum. Check every even \(12\le k\le26\) with \(A\ge1\): this bound exceeds \(14k\) for \((J,h)=(19,8)\) and \((18,9)\). Thus weight 19 is eliminated. A surviving pure weight-18 host needs at least ten heavy lows and cannot have two minimal ones. The spectrum is not excluded.
