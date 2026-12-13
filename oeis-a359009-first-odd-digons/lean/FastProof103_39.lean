import FastTree103
import FastReducedFactored

namespace A359009.FastProof103_39
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices103 FastTree103
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(82,182),(84,185),(86,187),(87,189),(88,190),(89,191),(90,192),(91,193),(92,194),(93,143),(94,143),(95,143),(96,143),(98,143),(99,143),(100,143),(101,143),(102,143),(103,143)],[(83,183),(85,186),(87,188),(88,190),(89,191),(90,192),(91,193),(92,194),(93,195),(94,144),(95,144),(96,144),(97,144),(98,144),(99,144),(100,144),(101,144),(102,144)],[(84,184),(86,187),(88,189),(89,191),(90,192),(91,193),(92,194),(93,195),(94,196),(95,145),(96,145),(97,145),(98,145),(99,145),(100,145),(101,145)],[(85,185),(87,188),(88,190),(89,191),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,146),(97,146),(98,146),(99,146),(100,146)],[(85,186),(87,188),(88,190),(89,191),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,198),(97,147),(98,147),(99,147)],[(86,187),(88,189),(89,191),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,198),(97,199),(98,148)],[(87,188),(89,190),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,198),(97,199)],[(88,189),(89,191),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,198)],[(89,190),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197)],[(90,191),(91,193),(92,194),(93,195),(94,196)],[(90,192),(91,193),(92,194),(93,195)],[(91,193),(92,194)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 103 data special 39 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<103,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 39≤a) (B : a≤39) (ab : a<b) (bc : b<c) (cn : c<103)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 103 a b) :
    special a b c=true∨CutOrSingle 103 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 103 data P (tree_support P M) data_size data_wf special rows 39 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof103_39
