import FastTree101
import FastReducedFactored

namespace A359009.FastProof101_39
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices101 FastTree101
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(82,180),(84,183),(85,185),(86,186),(87,187),(88,188),(89,189),(90,190),(91,191),(92,141),(93,141),(94,141),(95,141),(96,141),(97,141),(98,141),(99,141),(100,141),(101,141)],[(83,181),(85,184),(86,186),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,142),(94,142),(95,142),(96,142),(97,142),(98,142),(99,142),(100,142)],[(83,182),(85,184),(86,186),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,143),(95,143),(96,143),(97,143),(98,143),(99,143)],[(84,183),(86,185),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,144),(96,144),(97,144),(98,144)],[(85,184),(87,186),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,145),(97,145)],[(86,185),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,196)],[(87,186),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195)],[(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194)],[(88,188),(89,189),(90,190),(91,191),(92,192),(93,193)],[(89,189),(90,190),(91,191),(92,192)],[(90,190),(91,191)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 101 data special 39 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<101,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 39≤a) (B : a≤39) (ab : a<b) (bc : b<c) (cn : c<101)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 101 a b) :
    special a b c=true∨CutOrSingle 101 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 101 data P (tree_support P M) data_size data_wf special rows 39 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof101_39
