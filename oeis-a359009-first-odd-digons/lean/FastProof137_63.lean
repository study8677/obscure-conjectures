import FastTree137
import FastReducedQuadratic

namespace A359009.FastProof137_63
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices137 FastTree137
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(128,19170),(129,19171),(130,19172),(131,19173),(132,19174),(133,19175),(134,19107),(135,19107),(136,19107),(137,19107)],[(129,19171),(130,19172),(131,19173),(132,19174),(133,19175),(134,19176),(135,19108),(136,19108)],[(130,19172),(131,19173),(132,19174),(133,19175),(134,19176),(135,19177)],[(131,19173),(132,19174),(133,19175),(134,19176)],[(132,19174),(133,19175)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 137 data special 63 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<137,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 63≤a) (B : a≤63) (ab : a<b) (bc : b<c) (cn : c<137)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 137 a b) :
    special a b c=true∨CutOrSingle 137 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 137 data P (tree_support P M) data_size data_wf special rows 63 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof137_63
