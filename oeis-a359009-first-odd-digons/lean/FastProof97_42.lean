import FastTree97
import FastReducedFactored

namespace A359009.FastProof97_42
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices97 FastTree97
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(86,182),(87,183),(88,184),(89,185),(90,186),(91,187),(92,188),(93,140),(94,140),(95,140),(96,140),(97,140)],[(87,183),(88,184),(89,185),(90,186),(91,187),(92,188),(93,189),(94,141),(95,141),(96,141)],[(88,184),(89,185),(90,186),(91,187),(92,188),(93,189),(94,190),(95,142)],[(89,185),(90,186),(91,187),(92,188),(93,189),(94,190)],[(90,186),(91,187),(92,188),(93,189)],[(91,187),(92,188)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 97 data special 42 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<97,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 42≤a) (B : a≤42) (ab : a<b) (bc : b<c) (cn : c<97)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 97 a b) :
    special a b c=true∨CutOrSingle 97 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 97 data P (tree_support P M) data_size data_wf special rows 42 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof97_42
