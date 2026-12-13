import FastTree105
import FastReducedBool

namespace A359009.FastProof105_39
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices105 FastTree105
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(83,184),(86,188),(88,191),(90,183),(91,195),(92,196),(93,197),(94,145),(95,145),(96,145),(98,145),(100,145),(102,145),(103,145),(104,145),(105,145)],[(84,185),(87,184),(89,184),(91,184),(92,196),(93,197),(94,198),(95,146),(96,146),(97,146),(98,146),(100,146),(102,146),(103,146),(104,146)],[(85,185),(88,185),(90,185),(91,195),(92,196),(93,197),(94,198),(95,199),(96,147),(97,147),(98,147),(99,147),(101,148),(102,147),(103,147)],[(85,187),(88,186),(90,186),(92,186),(93,197),(94,198),(95,199),(96,200),(97,148),(98,148),(99,148),(100,148),(101,148),(102,148)],[(86,188),(89,187),(91,187),(93,187),(94,198),(95,199),(96,200),(97,201),(98,149),(99,149),(100,149),(101,149)],[(87,189),(89,192),(91,188),(93,188),(94,198),(95,199),(96,200),(97,201),(98,202),(99,150),(100,150)],[(88,189),(90,189),(92,189),(94,189),(95,199),(96,200),(97,201),(98,202),(99,203)],[(88,191),(90,193),(92,190),(94,190),(95,199),(96,200),(97,201),(98,202)],[(89,192),(91,194),(93,191),(94,198),(95,199),(96,200),(97,201)],[(90,193),(92,192),(94,192),(95,199),(96,200)],[(91,194),(93,193),(94,198),(95,199)],[(92,195),(94,194)],[(93,195)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 105 data special 39 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<105,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 39≤a) (B : a≤39) (ab : a<b) (bc : b<c) (cn : c<105)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 105 a b) :
    special a b c=true∨CutOrSingle 105 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 105 data P (tree_support P M) data_size data_wf special rows 39 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof105_39
