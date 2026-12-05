# Full E8 components in the order-187 residual spectrum

This concerns only high components whose generated lattice is of full
type E8. It does not classify exceptional E6/E7 components.

Represent H=17I-L by Gram rows h_v, and put w=(sum_v h_v)/17.
The row sums of H give (w,h_v)=1 and ||w||²=187/17=11.
Orthogonal projections onto the high-component spans are orthogonal.
For a subset T which is a union of high components, put
s_T=sum_{v∈T} h_v. Each internal row sum in H on T is at most 16,
so ||s_T||²<=16|T| and (w,s_T)=|T|. Cauchy–Schwarz gives
||proj_{span(T)} w||²>=|T|/16.

For any full E8 component C, its center c=proj_C(w) is in the dual
E8 lattice since it pairs to 1 with every generating root. E8 is even
and unimodular, so the squared norm is a positive even integer.
The trace bound gives |C|<=36, hence ||c||²+(166-|C|)/16<=11
forces ||c||²<4. Therefore c is a root.

Use twice-coordinate notation or the standard E8 roots
±e_i±e_j and the half-sign roots with even sign parity.
Every root can be sent to c=(1/2,...,1/2) by even signed permutations
and, if initially integral, reflection in this half-root before an
even sign change. The roots r with (c,r)=1 are 28 vectors e_i+e_j
and their 28 partners c-(e_i+e_j). Partner pairs have dot -1, hence
at most one can be used. Among a selection of pairs, choosing the
second root rather than the first switches adjacency across the
corresponding cut of the triangular graph T(8) on unordered pairs.
This follows because (r,c-s)=1-(r,s) for distinct pairs.

Thus |C|<=28. For k full E8 components, the orthogonal norm bound
gives 2k+(166-28k)/16<=11, so k<=2. If k=2 and their sizes sum to
M, then 4+(166-M)/16<=11 forces M>=54.

A high component must have even internal degrees in {10,12,14}.
* A selection of 26 pairs deletes two distinct vertices of T(8).
  The remaining original degrees do not all have the same parity:
  there is a remaining pair adjacent to exactly one removed vertex,
  and also a remaining pair adjacent to neither (use two points
  outside the union). Switching on an even number of vertices
  preserves all parities, and on an odd number flips them all,
  since the graph has 26 vertices. Thus 26 is impossible.
* A selection of 27 pairs deletes a vertex. The original odd-degree
  vertices are exactly its 12 neighbors. In odd order, the only
  switching cut that can make all degrees even is the cut between
  the odd- and even-degree vertices (derive the parity change for
  a vertex inside or outside the switched subset). The switch gives
  degree 16 at each of the 27 vertices: a neighbor of the deleted
  vertex has 6 neighbors in the set of 12 and 5 in the set of 15,
  so after switching it has 6+10; a nonneighbor has 8 in its own
  set of 15 and 4 in the set of 12, so after switching it has 8+8.
  Thus 27 is impossible.

If two full E8 components occur, both therefore have exactly 28
vertices. For one such component, sizes 26 and 27 are also impossible,
so its size is at most 25 or exactly 28. This does not rule out 187.

## Excluding size 28

In fact there is no 28-vertex full E8 high component. Suppose there
were one; the orientation chooses one root from each of all 28 pairs.
For a low vertex, write its Gram row as r+s, with r the projection
onto this E8 component. Integral pairings and unimodularity give
r in E8, with ||r||²<=3. Thus either r=0 or r is a root. In the
latter case ||s||²=1. Every nonzero r has all pairings with the 28
chosen roots in {0,1}, and consequently has a high neighbor there.
As before let c=(1/2,...,1/2).

* If (c,r)=2 then r=c, giving 28 high neighbors, impossible at
  degree 14. The case -2 gives r=-c and negative pairings.
* If (c,r)=1, r belongs to one of the 28 pairs. That pair's chosen
  root then pairs to 2 or -1 with r, impossible.
* If (c,r)=-1, put p=-r in the root slice. Its partner c-p must be
  chosen, since choosing p pairs negatively with r. Every other
  chosen root q has (p,q)=0: it has nonnegative pairing with the
  low root -p, while two roots from distinct pairs in the slice
  pair to 0 or 1. Consequently (c-p,q)=1 for all 27 other roots.
  This gives internal degree 27, impossible.
* It remains that (c,r)=0. An integral such root e_i-e_j would
  force unswitched orientation for the six pairs incident to i
  other than {i,j}, and switched orientation for the six
  analogous pairs at j. Let S be the set of switched pairs,
  k=|S|, and d_i the degree at coordinate i in the graph with
  edge set S. For pair {u,v}, its switched graph degree is
  12+k-2(d_u+d_v) if outside S, and 12-k+2(d_u+d_v) otherwise.
  Every degree lies in {10,12,14}, so every d_u+d_v lies within 1
  of k/2. But d_j-d_i>=6, contradicting
  this bound by pairing each with any third coordinate.
  Thus r is a half-sign root with four negative coordinates.

Let N_r denote the 4-set of negative coordinates. Pairs inside N_r
must be switched, pairs inside its complement must be unswitched,
and each such pair receives exactly one adjacency
from this low vertex in the pair-indexed graph (there are 12 such
pairs in total). For two such low projections r,r', if
|N_r\N_{r'}|>=2, a pair in that difference would be forced both
switched and unswitched. Thus their negative sets differ by at most
one exchange. A family of 4-sets with this property is contained
either in a star (all contain one 3-set T) or in a top (all are
contained in one 5-set), which becomes a star on taking complements.
To see the classification, take two distinct sets A and B. Any
other set either contains A∩B or lies in A∪B. If a set of the latter
kind does not contain A∩B, it precludes a star member outside A∪B.

Use the star description (the top is symmetric) and write the sets
as T∪{j} for j outside T. For any i in T and j outside T, the high
vertex {i,j} must have a low neighbor, by the odd-low-degree identity.
Among these shapes, only T∪{j} can attach to it, since otherwise the
pair has one coordinate on each side of the sign split. Hence all
five shapes occur.

For any two of the five shapes, the two distinct projected roots
pair to 1. Their unit residuals s,s' therefore pair to -1 or 0,
because their full low-low entry of H is 0 or 1. The value -1
would mean s'=-s; impossible since (w,s)=(w,s')=1, as
(c,r)=(c,r')=0 and (w,h_l)=1 for every vertex. The five low vertices
therefore form a clique. Each has twelve high neighbors in
this component and at least four low neighbors, contradicting
its total degree 14.

This rules out sizes 26, 27 and 28 for a full E8 high component.
The previous size budget consequently permits at most one such
component in the residual order-187 graph. Exceptional E6/E7
and ordinary line-graph components are not resolved.

## Odd sizes 23 and 25

For any odd number of selected pair indices there is a unique switch
cut that makes all internal degrees even: the parity classes of the
induced triangular graph. Enumerating the deleted pairs thus uniquely
determines the orientation up to switching every root simultaneously,
which is an E8 isometry on the slice (the negative of reflection in c).
The independent verifier checks all C(28,5)=98,280 selections for size
23; none has the required internal degrees. For size 25 it checks
C(28,3)=3,276 selections, of which 2,016 satisfy the degree range.

For those, each low projection onto the full E8 span must be either
zero or an E8 root. Retain only roots with dots 0 or 1 to the selected
roots and at most 14 positive pairings. A particular projection root
can occur at most twice because the residual unit vectors of any two
copies must be antipodal (the full low-low pairing is 0 or 1).
If the root has center pairing different from 1, even two copies
are impossible: both antipodal residuals would pair to the same
nonzero value 1-(c,r) with w. Summing these exact local capacities
over the allowed roots fails to supply the required number of low
neighbors for at least one selected high row in every size-25
selection. Consequently 23 and 25 are also excluded. Size 21 does
not close with these conditions; no assertion is made for it.

## Excluding size 22

The same orthogonal norm bound gives
2+(166-|C|)/16<=11, so any full E8 component has at least 22 vertices.
For size 22 equality holds. Write T for the other 144 high vertices.
Then every row of H on T has sum 16, and equality in Cauchy–Schwarz
forces the projection of w onto their span to be exactly s_T/16.
The projections onto the spans of C and T exhaust ||w||²=11.
For any low vertex with E8 projection r, let k be its number of
neighbors in T. Its row sum therefore gives
1=(w,h_l)=(c,r)+k/16.
The first term is an integer by the E8 lattice argument, because
r is zero or an E8 root, and 0<=k<=14. Hence k=0 at every low
vertex. This contradicts every vertex of T having at least one
low neighbor. Size 22 is excluded.

Combining the results, a full E8 component, if present, must have
exactly 24 vertices and there can be at most one. This leaves the
24-vertex case, as well as E6/E7 and line-graph alternatives.
