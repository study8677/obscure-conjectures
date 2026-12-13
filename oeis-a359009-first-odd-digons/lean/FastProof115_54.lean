import FastTree115
import FastReducedBool

namespace A359009.FastProof115_54
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices115 FastTree115
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(110,224),(111,225),(112,226),(113,227),(114,170),(115,170)],[(111,225),(112,226),(113,227),(114,228)],[(112,226),(113,227)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 115 data special 54 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<115,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 54≤a) (B : a≤54) (ab : a<b) (bc : b<c) (cn : c<115)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 115 a b) :
    special a b c=true∨CutOrSingle 115 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 115 data P (tree_support P M) data_size data_wf special rows 54 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof115_54
