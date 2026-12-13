import FastTree107
import FastReducedBool

namespace A359009.FastProof107_41
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices107 FastTree107
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(86,190),(89,189),(91,189),(93,189),(94,200),(95,201),(96,202),(97,149),(98,149),(99,149),(101,150),(103,149),(104,149),(105,149),(106,149),(107,149)],[(87,191),(89,194),(91,196),(93,190),(94,200),(95,201),(96,202),(97,203),(98,150),(99,150),(100,150),(101,150),(103,151),(104,150),(105,150),(106,150)],[(88,192),(90,195),(92,191),(94,191),(95,201),(96,202),(97,203),(98,204),(99,151),(100,151),(101,151),(102,151),(103,151),(104,151),(105,151)],[(89,192),(91,192),(93,192),(94,200),(95,201),(96,202),(97,203),(98,204),(99,205),(100,152),(101,152),(102,152),(103,152),(104,152)],[(89,194),(91,196),(93,193),(95,193),(96,202),(97,203),(98,204),(99,205),(100,206),(101,153),(102,153),(103,153)],[(90,195),(92,197),(94,194),(95,201),(96,202),(97,203),(98,204),(99,205),(100,206),(101,207),(102,154)],[(91,196),(93,198),(95,195),(96,202),(97,203),(98,204),(99,205),(100,206),(101,207)],[(92,197),(94,196),(95,201),(96,202),(97,203),(98,204),(99,205),(100,206)],[(93,198),(95,197),(96,202),(97,203),(98,204),(99,205)],[(94,198),(95,201),(96,202),(97,203),(98,204)],[(94,200),(95,201),(96,202),(97,203)],[(95,201),(96,202)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 107 data special 41 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<107,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 41≤a) (B : a≤41) (ab : a<b) (bc : b<c) (cn : c<107)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 107 a b) :
    special a b c=true∨CutOrSingle 107 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 107 data P (tree_support P M) data_size data_wf special rows 41 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof107_41
