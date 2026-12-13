import FastTree107
import FastReducedBool

namespace A359009.FastProof107_46
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices107 FastTree107
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(94,200),(95,201),(96,202),(97,203),(98,204),(99,205),(100,206),(101,207),(102,154),(103,154),(104,154),(105,154),(106,154),(107,154)],[(95,201),(96,202),(97,203),(98,204),(99,205),(100,206),(101,207),(102,208),(103,155),(104,155),(105,155),(106,155)],[(96,202),(97,203),(98,204),(99,205),(100,206),(101,207),(102,208),(103,209),(104,156),(105,156)],[(97,203),(98,204),(99,205),(100,206),(101,207),(102,208),(103,209),(104,210)],[(98,204),(99,205),(100,206),(101,207),(102,208),(103,209)],[(99,205),(100,206),(101,207),(102,208)],[(100,206),(101,207)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 107 data special 46 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<107,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 46≤a) (B : a≤46) (ab : a<b) (bc : b<c) (cn : c<107)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 107 a b) :
    special a b c=true∨CutOrSingle 107 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 107 data P (tree_support P M) data_size data_wf special rows 46 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof107_46
