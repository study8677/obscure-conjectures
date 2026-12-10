# Fourth diagonal of Conjecture 1: AWGN error coefficient

For every fixed integer k ≥ 3, set n=k+4 and M=n+k. The coefficient in
Eq. (92) of [Zlatanov, arXiv:2608.25805v1](https://arxiv.org/html/2608.25805v1)
equals 4k(k−1) on this diagonal. The rest of the conjecture is not claimed
here. The new part is the geometric lower bound proved in
PROOF_FOURTH_DIAGONAL_GEOMETRY.md. The paper's already proved Corollary 2
is used for the receiver step and is not rederived from Gaussian
probability in this package.

1. The fixed dimension and size are in the intermediate orthoplex
   range: n≥4, 3≤k≤n−1, n+1<M<2n. The packing shift is zero
   (matching lower and upper packing bounds); in particular it is <1.
2. Eq. (27) uses **ordered** pairs and scale nγ/4 with that shift.
   Eq. (30) minimizes over exactly M unit vectors. For any sufficiently
   large scale, the Lean geometric theorem bounds all unit codes
   from below and exhibits one code meeting the matching upper bound
   up to an arbitrary epsilon. The same bounds hold for the
   minimum at SNR γ because n is fixed and positive.
3. Corollary 2, Eq. (34), states that the optimized normalized exact
   ML error minus the soft optimum is O((nγ)⁻¹). For any fixed
   epsilon > 0, the discrepancy is smaller than epsilon once γ
   exceeds the setup threshold plus C/(n·epsilon). Thus it vanishes.
   The definition in Eq. (35) gives the same limiting coefficient.

`AWGNGeneralFourthPaperLimit.lean` proves both the soft optimum and the
receiver-limit transfer. The soft optimum minimizes the paper objective;
the packing predicate and Eq. (34) bound are ordinary theorem premises
matching the paper. The axiom audit is in FOURTH_PAPER_TRANSFER_AXIOMS.txt.
`scripts/verify_fourth_paper_transfer.py` only tests finite exact-rational
threshold and scale arithmetic, not Eq. (34) or the Gaussian receiver model.

This checkpoint is not independently approved and has not been published.
