# OEIS A280940 and A384225: per-part equality

The theorem `DivisorFold.oeis_rowwise` in `Pulse.lean` proves equality
of complete lists for every n≥1, and hence the flattened sequences.
The formal divisor scan uses the actual consecutive-gap condition;
the geometric scan independently starts from the periodic OEIS pulses.

## Exact statements and prior work

- [A280940, revision 40](https://oeis.org/A280940/internal) counts subparts
  in the k-th part of the symmetric representation of sigma(n), left
  to right. Pol's 13 January 2026 conjecture identifies this count with
  the number of odd terms of the k-th contiguous maximal 2-dense
  divisor block. [A384225, revision 47](https://oeis.org/A384225/internal)
  defines that odd count and labels the duplicate-sequence claim
  Conjecture 1. Both flattened sequences have offset 1; the claim is
  stronger row-by-row.
- [A249223 and Hoft's cited width identity](https://oeis.org/A249223)
  identify the left-half width at position i with the number of
  divisors d of n satisfying d≤i<2d. The left half has length
  r=floor((sqrt(8n+1)−1)/2); the full row [A262045](https://oeis.org/A262045)
  is that left half followed by its reverse, with the innermost
  value repeated. Rows of [A237048](https://oeis.org/A237048) give
  the independent periodic signed-pulse construction, and
  [A279387](https://oeis.org/A279387/internal) describes layers and
  subpart starts/ends, including a proof of the total odd-divisor
  count. Equality of a global total does not identify the k-th part.
- [Left to Solve A384225](https://lefttosolve.com/p/oeis-a384225)
  verifies only its Conjecture 2 (odd count vs full block size)
  in the displayed Lean theorem. It does not mention A280940 in
  its theorem. [Left to Solve A401249](https://lefttosolve.com/p/oeis-a401249)
  verifies the first-block extremum of the odd count, not the geometric
  part-by-part bridge. A237271 Conjecture 2 (row lengths) has a prior
  AlphaProof proof. No primary proof of the rowwise A280940 claim
  surfaced in the exact-title, GitHub, equation searches
  checked; don't make an absolute priority claim.

## Width columns and component correspondence

Fix n≥1 and write r as above; equivalently
r(r+1)≤2n<(r+1)(r+2). Write W(i)=#{d|n : d≤i<2d} for the left
width, 0≤i≤r, and use P=(W(1),...,W(r),W(r),...,W(1)).
A geometric part is a maximal run of positive widths. At level j≥1 a
subpart starts at a position i of P precisely when P(i−1)<j≤P(i);
use P(0)=0. This is the connected-run definition of successive unit
layers along the path, not a count of connected components of
arbitrary columns with endpoints identified. Consequently a width
increase by 1 contributes one subpart to its geometric part.

For each divisor d use the integer interval I_d=[d,2d−1]. Two consecutive
divisors d,e have intervals overlapping or adjacent exactly when e≤2d.
The intervals of one maximal divisor block thus fill the integer
interval from its first divisor to twice its last minus one; distinct
blocks' intervals are separated by at least one integer column.
Intersecting their union with [1,r] describes the positive left-width
components. A block has a left component iff it contains a divisor ≤r.

The complement involution d↦n/d reverses the divisor list and preserves
the threshold e≤2d under reversal. Hence it reverses the list of blocks.
For complements d,t with dt=n, the cutoff identities are

    d≤r       iff d<2t,
    2d≤r      iff 2d<t.

Indeed k≤r iff k(k+1)≤2n; substitute k=d or 2d and cancel the positive
factor. If a block B's interval contains r, there is d∈B with d≤r<2d.
Then d<2t and t≤2d, so t/d and d/t are both at most 2. A string of
ordered divisors whose extreme ratio is at most 2 has no intervening
gap above 2; hence t is in B and B is self-complementary. This is
the only left component reaching the fold.

If a block has a left component ending before r, its last divisor d
satisfies 2d≤r; by the second identity t=n/d>2d, so t>r by the first
identity applied to t. The entire reciprocal block therefore has
all divisors above r. Conversely if a block has all divisors above r,
each such divisor t satisfies t≥2d with d=n/t, which implies d<2t
and hence d≤r. Thus every block without a left component is the
reciprocal of a block with a left component, and this component
cannot touch r (by self-reciprocity in that case). P reflects the
left components in reverse order, merging just the two halves
of the positive fold component, if any. It follows that parts of
P correspond in order to the divisor blocks: each left component
keeps its block name; its reflected companion is assigned the
reciprocal block.

## A subpart in the correct block for each odd divisor

For 1≤i≤r, the change in W at i is [i divides n] minus
[there exists d|n with 2d=i]. At most one divisor starts and at
most one ends at that position. If an even i divides n then its
half also divides n, so there is no rise from an even divisor.
The rises on the left are exactly the odd divisors d≤r, at
column d and in their own divisor block.

By reflection, every rise on the right comes from a drop on the
left at index k=2t≤r, with t|n but 2t not dividing n. There is no
change at the central repeat. The complement d=n/t is odd because
2t|n iff 2|d. As d is odd, the second cutoff identity and the first
one applied to d show 2t≤r iff d>r (the only potentially different
case d=2t is impossible). The rising right column corresponds
to left column 2t−1; the interval I_t covers it, so its named
reflected block is the reciprocal of the block containing t.
This is exactly the block of odd divisor d. These maps are inverse
because the matching left drop recovers t uniquely and then d;
left and right columns are disjoint. All increases are of size
one, so this is a bijection of odd divisors within each named block
with starts of unit-layer subparts within its corresponding part.

This proves the full row claim, A280940 = A384225; in particular
the minimum geometric subpart count is A401249. The separate
right-border assertion follows given first-border equality and the
brief complement-chain proof: for each odd divisor d of n the
complete 2-power tower from d to 2^v*d lies inside its block, so
counts of odd and top-valuation elements match within each block.
Reciprocal swaps those levels and reverses blocks, giving a
palindromic row of odd counts. First-border equality is prior
Left to Solve work; not claimed new.

## Equivalent ordered-flag proof used by Lean

Mark an odd divisor d if it begins a divisor block. This is equivalent
to having no divisor e<d with d≤2e. The first divisor of any block is
odd: if d is even, the divisor d/2 precludes a strict gap. Mark a rise of
the folded widths if its preceding width is zero, i.e. if it starts a
geometric part.

On the left, W(d−1)>0 iff some divisor e<d satisfies d≤2e. On the
right, the preceding width is W(2t), t=n/d; it is positive iff there
is a divisor s in (t,2t]. Taking reciprocals turns this condition
into e<d and d≤2e. Corresponding starts thus carry identical marks.
The index map from odd divisors to rises is strictly increasing.
Reading the counts between marks gives identical ordered rows.

The pulse formula in A237048 contributes +1 at an odd k dividing n
and −1 at an even k dividing n−k/2, within existing columns. For
even k=2d the latter is exactly d|n and k not dividing n, since
the quotient n/d must be odd. This is exactly the interval width
change by the two endpoint indicators, starting at width zero.
Prefix sums therefore establish the source pulse-width link in Lean.

## Independent script

Run `PYTHONDONTWRITEBYTECODE=1 python3 scripts/replay.py`. It tests
200,000 rows from independently sorted divisors and mirrored integer
interval events; it also computes 15,000 rows directly from the
periodic raw A237048 formula, with no use of divisor widths on that
side. These are finite numerical tests, not substitutes for either
the written proof or the formal row proof.
