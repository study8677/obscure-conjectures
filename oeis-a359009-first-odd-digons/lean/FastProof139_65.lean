import FastTree139
import FastReducedQuadratic

namespace A359009.FastProof139_65
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices139 FastTree139
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(132,19730),(133,19731),(134,19732),(135,19733),(136,19734),(137,19665),(138,19665),(139,19665)],[(133,19731),(134,19732),(135,19733),(136,19734),(137,19735),(138,19666)],[(134,19732),(135,19733),(136,19734),(137,19735)],[(135,19733),(136,19734)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 139 data special 65 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<139,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 65≤a) (B : a≤65) (ab : a<b) (bc : b<c) (cn : c<139)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 139 a b) :
    special a b c=true∨CutOrSingle 139 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 139 data P (tree_support P M) data_size data_wf special rows 65 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof139_65
