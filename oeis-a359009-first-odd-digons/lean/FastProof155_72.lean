import FastTree155
import FastReducedQuadratic

namespace A359009.FastProof155_72
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices155 FastTree155
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(146,24480),(147,24481),(148,24482),(149,24483),(150,24484),(151,24485),(152,24408),(153,24408),(154,24408),(155,24408)],[(147,24481),(148,24482),(149,24483),(150,24484),(151,24485),(152,24486),(153,24409),(154,24409)],[(148,24482),(149,24483),(150,24484),(151,24485),(152,24486),(153,24487)],[(149,24483),(150,24484),(151,24485),(152,24486)],[(150,24484),(151,24485)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 155 data special 72 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<155,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 72≤a) (B : a≤72) (ab : a<b) (bc : b<c) (cn : c<155)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 155 a b) :
    special a b c=true∨CutOrSingle 155 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 155 data P (tree_support P M) data_size data_wf special rows 72 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof155_72
