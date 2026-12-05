# Order 189, degrees 56 and 60: rank-one case (3,51,63)

The rank-one Gram vectors have norms squared 4 (12 low vertices) or
16 (177 high vertices). Rescale for the eigen-neighbor equation so
low vertices have signed weight +/-1 and high vertices +/-2.
The centered sum of weights gives |h_+-h_-|<=6 for the two high
sign counts.

At a high vertex relative to its sign, let a and b count same- and
opposite-sign high neighbors, c and d count the corresponding low
neighbors. Then a+b+c+d=60 and 2a-2b+c-d=114, hence 4b+c+3d=6.
In particular b<=1. An adjacent pair of opposite-sign high vertices
would have exactly 7 common neighbors (actual Gram dot -16, off=17,
degree sum 120 and y+z=114). None can be high because each vertex
already uses its only opposite high neighbor on the other endpoint.
Each endpoint has at most two low neighbors when b=1. Contradiction.
So there are no cross-sign high edges, and every opposite high
pair has exactly one common neighbor, necessarily low.

For a low vertex write P,M for numbers of high neighbors with its
sign and opposite sign. Write H=P+M, leaving 56-H low neighbors.
Its eigen-neighbor target in its signed direction is 53, hence
2(P-M)>=53-(56-H)=H-3. For H>=3 this gives
4PM<=H^2-(H-3)^2/4, increasing for H in [3,56], and PM<=608.
For H<3 the same bound PM<=608 is immediate.
Counting all opposite-sign high pairs via their unique common low
neighbor gives h_+ h_-<=12*608=7296. But centering gives
4h_+ h_-=177^2-(h_+-h_-)^2>=177^2-36>4*7296. Contradiction.
This closes this specific order-189 spectrum.
