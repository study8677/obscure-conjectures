import FastTree109
import FastReducedBool

namespace A359009.FastProof109_42
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices109 FastTree109
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(88,194),(91,193),(93,193),(94,202),(95,203),(96,204),(97,205),(98,206),(99,152),(100,152),(101,152),(103,153),(105,152),(106,152),(107,152),(108,152),(109,152)],[(89,195),(91,198),(93,200),(95,194),(96,204),(97,205),(98,206),(99,207),(100,153),(101,153),(102,153),(103,153),(105,154),(106,153),(107,153),(108,153)],[(90,196),(92,199),(94,195),(96,195),(97,205),(98,206),(99,207),(100,208),(101,154),(102,154),(103,154),(104,154),(105,154),(106,154),(107,154)],[(91,196),(93,196),(95,196),(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,155),(103,155),(104,155),(105,155),(106,155)],[(91,198),(93,200),(95,197),(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,156),(104,156),(105,156)],[(92,199),(94,201),(96,198),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,211),(104,157)],[(93,200),(95,199),(97,199),(98,206),(99,207),(100,208),(101,209),(102,210),(103,211)],[(94,201),(96,200),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210)],[(95,202),(97,201),(98,206),(99,207),(100,208),(101,209)],[(96,202),(97,205),(98,206),(99,207),(100,208)],[(96,204),(97,205),(98,206),(99,207)],[(97,205),(98,206)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 109 data special 42 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<109,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 42≤a) (B : a≤42) (ab : a<b) (bc : b<c) (cn : c<109)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 109 a b) :
    special a b c=true∨CutOrSingle 109 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 109 data P (tree_support P M) data_size data_wf special rows 42 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof109_42
