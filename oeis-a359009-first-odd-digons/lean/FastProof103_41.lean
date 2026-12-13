import FastTree103
import FastReducedFactored

namespace A359009.FastProof103_41
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices103 FastTree103
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(85,186),(87,188),(88,190),(89,191),(90,192),(91,193),(92,194),(93,195),(94,196),(95,145),(96,145),(97,145),(98,145),(99,145),(100,145),(101,145),(102,145),(103,145)],[(86,187),(88,189),(89,191),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,146),(97,146),(98,146),(99,146),(100,146),(101,146),(102,146)],[(87,188),(88,190),(89,191),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,198),(97,147),(98,147),(99,147),(100,147),(101,147)],[(88,189),(89,191),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,198),(97,199),(98,148),(99,148),(100,148)],[(89,190),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,198),(97,199),(98,200),(99,149)],[(89,191),(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,198),(97,199),(98,200)],[(90,192),(91,193),(92,194),(93,195),(94,196),(95,197),(96,198),(97,199)],[(91,193),(92,194),(93,195),(94,196),(95,197),(96,198)],[(92,194),(93,195),(94,196),(95,197)],[(93,195),(94,196)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 103 data special 41 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<103,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 41≤a) (B : a≤41) (ab : a<b) (bc : b<c) (cn : c<103)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 103 a b) :
    special a b c=true∨CutOrSingle 103 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 103 data P (tree_support P M) data_size data_wf special rows 41 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof103_41
