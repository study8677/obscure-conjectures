import FastTree101
import FastReducedFactored

namespace A359009.FastProof101_41
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices101 FastTree101
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(85,184),(86,186),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,143),(95,143),(96,143),(97,143),(98,143),(99,143),(100,143),(101,143)],[(86,185),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,144),(96,144),(97,144),(98,144),(99,144),(100,144)],[(86,186),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,145),(97,145),(98,145),(99,145)],[(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,196),(97,146),(98,146)],[(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,196),(97,197)],[(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,196)],[(90,190),(91,191),(92,192),(93,193),(94,194),(95,195)],[(91,191),(92,192),(93,193),(94,194)],[(92,192),(93,193)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 101 data special 41 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<101,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 41≤a) (B : a≤41) (ab : a<b) (bc : b<c) (cn : c<101)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 101 a b) :
    special a b c=true∨CutOrSingle 101 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 101 data P (tree_support P M) data_size data_wf special rows 41 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof101_41
