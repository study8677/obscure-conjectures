import FastTree105
import FastReducedBool

namespace A359009.FastProof105_41
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices105 FastTree105
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(86,188),(88,191),(90,187),(91,195),(92,196),(93,197),(94,198),(95,199),(96,147),(97,147),(98,147),(99,147),(101,148),(102,147),(103,147),(104,147),(105,147)],[(87,188),(89,188),(91,188),(92,196),(93,197),(94,198),(95,199),(96,200),(97,148),(98,148),(99,148),(100,148),(101,148),(102,148),(103,148),(104,148)],[(87,190),(89,192),(91,189),(92,196),(93,197),(94,198),(95,199),(96,200),(97,201),(98,149),(99,149),(100,149),(101,149),(102,149),(103,149)],[(88,191),(90,193),(92,190),(93,197),(94,198),(95,199),(96,200),(97,201),(98,202),(99,150),(100,150),(101,150),(102,150)],[(89,192),(91,191),(93,191),(94,198),(95,199),(96,200),(97,201),(98,202),(99,203),(100,151),(101,151)],[(90,193),(92,192),(93,197),(94,198),(95,199),(96,200),(97,201),(98,202),(99,203),(100,204)],[(91,194),(93,193),(94,198),(95,199),(96,200),(97,201),(98,202),(99,203)],[(92,194),(93,197),(94,198),(95,199),(96,200),(97,201),(98,202)],[(92,196),(93,197),(94,198),(95,199),(96,200),(97,201)],[(93,197),(94,198),(95,199),(96,200)],[(94,198),(95,199)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 105 data special 41 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<105,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 41≤a) (B : a≤41) (ab : a<b) (bc : b<c) (cn : c<105)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 105 a b) :
    special a b c=true∨CutOrSingle 105 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 105 data P (tree_support P M) data_size data_wf special rows 41 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof105_41
