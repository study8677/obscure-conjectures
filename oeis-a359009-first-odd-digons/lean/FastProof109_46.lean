import FastTree109
import FastReducedBool

namespace A359009.FastProof109_46
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices109 FastTree109
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(94,202),(95,203),(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,156),(104,156),(105,156),(106,156),(107,156),(108,156),(109,156)],[(95,203),(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,211),(104,157),(105,157),(106,157),(107,157),(108,157)],[(96,204),(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,211),(104,212),(105,158),(106,158),(107,158)],[(97,205),(98,206),(99,207),(100,208),(101,209),(102,210),(103,211),(104,212),(105,213),(106,159)],[(98,206),(99,207),(100,208),(101,209),(102,210),(103,211),(104,212),(105,213)],[(99,207),(100,208),(101,209),(102,210),(103,211),(104,212)],[(100,208),(101,209),(102,210),(103,211)],[(101,209),(102,210)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 109 data special 46 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<109,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 46≤a) (B : a≤46) (ab : a<b) (bc : b<c) (cn : c<109)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 109 a b) :
    special a b c=true∨CutOrSingle 109 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 109 data P (tree_support P M) data_size data_wf special rows 46 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof109_46
