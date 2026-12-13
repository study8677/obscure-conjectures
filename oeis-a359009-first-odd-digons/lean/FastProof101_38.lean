import FastTree101
import FastReducedFactored

namespace A359009.FastProof101_38
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices101 FastTree101
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(80,178),(82,181),(84,183),(85,185),(86,186),(87,187),(88,188),(89,189),(90,190),(91,140),(92,140),(93,140),(94,140),(96,140),(97,140),(98,140),(99,140),(100,140),(101,140)],[(81,179),(83,182),(85,184),(86,186),(87,187),(88,188),(89,189),(90,190),(91,191),(92,141),(93,141),(94,141),(95,141),(96,141),(97,141),(98,141),(99,141),(100,141)],[(82,180),(84,183),(86,185),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,142),(94,142),(95,142),(96,142),(97,142),(98,142),(99,142)],[(83,181),(85,184),(86,186),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,143),(95,143),(96,143),(97,143),(98,143)],[(83,182),(85,184),(87,186),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,144),(96,144),(97,144)],[(84,183),(86,185),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,145)],[(85,184),(87,186),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195)],[(86,185),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194)],[(87,186),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193)],[(88,187),(89,189),(90,190),(91,191),(92,192)],[(88,188),(89,189),(90,190),(91,191)],[(89,189),(90,190)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 101 data special 38 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<101,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 38≤a) (B : a≤38) (ab : a<b) (bc : b<c) (cn : c<101)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 101 a b) :
    special a b c=true∨CutOrSingle 101 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 101 data P (tree_support P M) data_size data_wf special rows 38 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof101_38
