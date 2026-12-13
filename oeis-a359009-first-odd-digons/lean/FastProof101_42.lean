import FastTree101
import FastReducedFactored

namespace A359009.FastProof101_42
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices101 FastTree101
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(86,186),(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,144),(96,144),(97,144),(98,144),(99,144),(100,144),(101,144)],[(87,187),(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,145),(97,145),(98,145),(99,145),(100,145)],[(88,188),(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,196),(97,146),(98,146),(99,146)],[(89,189),(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,196),(97,197),(98,147)],[(90,190),(91,191),(92,192),(93,193),(94,194),(95,195),(96,196),(97,197)],[(91,191),(92,192),(93,193),(94,194),(95,195),(96,196)],[(92,192),(93,193),(94,194),(95,195)],[(93,193),(94,194)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 101 data special 42 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<101,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 42≤a) (B : a≤42) (ab : a<b) (bc : b<c) (cn : c<101)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 101 a b) :
    special a b c=true∨CutOrSingle 101 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 101 data P (tree_support P M) data_size data_wf special rows 42 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof101_42
