import FastTree105
import FastReducedBool

namespace A359009.FastProof105_43
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices105 FastTree105
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(89,192),(91,191),(92,196),(93,197),(94,198),(95,199),(96,200),(97,201),(98,149),(99,149),(100,149),(101,149),(102,149),(103,149),(104,149),(105,149)],[(90,193),(91,195),(92,196),(93,197),(94,198),(95,199),(96,200),(97,201),(98,202),(99,150),(100,150),(101,150),(102,150),(103,150),(104,150)],[(91,193),(92,196),(93,197),(94,198),(95,199),(96,200),(97,201),(98,202),(99,203),(100,151),(101,151),(102,151),(103,151)],[(91,195),(92,196),(93,197),(94,198),(95,199),(96,200),(97,201),(98,202),(99,203),(100,204),(101,152),(102,152)],[(92,196),(93,197),(94,198),(95,199),(96,200),(97,201),(98,202),(99,203),(100,204),(101,205)],[(93,197),(94,198),(95,199),(96,200),(97,201),(98,202),(99,203),(100,204)],[(94,198),(95,199),(96,200),(97,201),(98,202),(99,203)],[(95,199),(96,200),(97,201),(98,202)],[(96,200),(97,201)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 105 data special 43 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<105,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 43≤a) (B : a≤43) (ab : a<b) (bc : b<c) (cn : c<105)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 105 a b) :
    special a b c=true∨CutOrSingle 105 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 105 data P (tree_support P M) data_size data_wf special rows 43 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof105_43
