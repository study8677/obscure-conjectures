import FastTree111
import FastReducedBool

namespace A359009.FastProof111_46
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices111 FastTree111
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(95,204),(96,206),(97,207),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,158),(105,158),(106,158),(107,158),(108,158),(109,158),(110,158),(111,158)],[(96,204),(97,207),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,159),(106,159),(107,159),(108,159),(109,159),(110,159)],[(96,206),(97,207),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,160),(107,160),(108,160),(109,160)],[(97,207),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,216),(107,161),(108,161)],[(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,216),(107,217)],[(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,216)],[(100,210),(101,211),(102,212),(103,213),(104,214),(105,215)],[(101,211),(102,212),(103,213),(104,214)],[(102,212),(103,213)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 111 data special 46 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<111,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 46≤a) (B : a≤46) (ab : a<b) (bc : b<c) (cn : c<111)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 111 a b) :
    special a b c=true∨CutOrSingle 111 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 111 data P (tree_support P M) data_size data_wf special rows 46 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof111_46
