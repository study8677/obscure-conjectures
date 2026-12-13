import FastTree107
import FastReducedBool

namespace A359009.FastProof107_40
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices107 FastTree107
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(85,188),(88,187),(90,187),(92,187),(93,199),(94,200),(95,201),(96,148),(97,148),(98,148),(100,148),(102,148),(104,148),(105,148),(106,148),(107,148)],[(86,189),(89,188),(91,188),(93,188),(94,200),(95,201),(96,202),(97,149),(98,149),(99,149),(100,149),(102,149),(104,149),(105,149),(106,149)],[(86,190),(89,189),(91,189),(93,189),(94,200),(95,201),(96,202),(97,203),(98,150),(99,150),(100,150),(101,150),(103,151),(104,150),(105,150)],[(87,191),(90,190),(92,190),(94,190),(95,201),(96,202),(97,203),(98,204),(99,151),(100,151),(101,151),(102,151),(103,151),(104,151)],[(88,192),(90,195),(92,197),(94,191),(95,201),(96,202),(97,203),(98,204),(99,205),(100,152),(101,152),(102,152),(103,152)],[(89,193),(91,196),(93,192),(95,192),(96,202),(97,203),(98,204),(99,205),(100,206),(101,153),(102,153)],[(89,194),(91,196),(93,193),(95,193),(96,202),(97,203),(98,204),(99,205),(100,206),(101,207)],[(90,195),(92,197),(94,194),(96,194),(97,203),(98,204),(99,205),(100,206)],[(91,196),(93,198),(95,195),(96,202),(97,203),(98,204),(99,205)],[(92,197),(94,196),(96,196),(97,203),(98,204)],[(93,198),(95,197),(96,202),(97,203)],[(94,199),(96,198)],[(95,199)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 107 data special 40 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<107,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 40≤a) (B : a≤40) (ab : a<b) (bc : b<c) (cn : c<107)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 107 a b) :
    special a b c=true∨CutOrSingle 107 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 107 data P (tree_support P M) data_size data_wf special rows 40 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof107_40
