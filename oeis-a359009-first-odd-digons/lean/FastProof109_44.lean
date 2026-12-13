import FastTree109
import FastReducedBool

namespace A359009.FastProof109_44
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices109 FastTree109
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(91,198),(93,200),(95,197),(96,204),(97,205),(98,206),(99,207),(100,208),(101,154),(102,154),(103,154),(104,154),(105,154),(106,154),(107,154),(108,154),(109,154)],[(92,199),(94,198),(95,203),(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,155),(103,155),(104,155),(105,155),(106,155),(107,155),(108,155)],[(93,200),(95,199),(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,156),(104,156),(105,156),(106,156),(107,156)],[(94,201),(95,203),(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,211),(104,157),(105,157),(106,157)],[(95,201),(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,211),(104,212),(105,158)],[(95,203),(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,211),(104,212)],[(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,211)],[(97,205),(98,206),(99,207),(100,208),(101,209),(102,210)],[(98,206),(99,207),(100,208),(101,209)],[(99,207),(100,208)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 109 data special 44 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<109,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 44≤a) (B : a≤44) (ab : a<b) (bc : b<c) (cn : c<109)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 109 a b) :
    special a b c=true∨CutOrSingle 109 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 109 data P (tree_support P M) data_size data_wf special rows 44 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof109_44
