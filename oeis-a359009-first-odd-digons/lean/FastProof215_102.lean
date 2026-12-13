import FastTree215
import FastReducedQuadratic

namespace A359009.FastProof215_102
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices215 FastTree215
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(206,46860),(207,46861),(208,46862),(209,46863),(210,46864),(211,46865),(212,46758),(213,46758),(214,46758),(215,46758)],[(207,46861),(208,46862),(209,46863),(210,46864),(211,46865),(212,46866),(213,46759),(214,46759)],[(208,46862),(209,46863),(210,46864),(211,46865),(212,46866),(213,46867)],[(209,46863),(210,46864),(211,46865),(212,46866)],[(210,46864),(211,46865)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 215 data special 102 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<215,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 102≤a) (B : a≤102) (ab : a<b) (bc : b<c) (cn : c<215)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 215 a b) :
    special a b c=true∨CutOrSingle 215 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 215 data P (tree_support P M) data_size data_wf special rows 102 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof215_102
