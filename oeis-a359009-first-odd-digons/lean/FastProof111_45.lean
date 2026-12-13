import FastTree111
import FastReducedBool

namespace A359009.FastProof111_45
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices111 FastTree111
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(93,202),(95,204),(97,201),(98,208),(99,209),(100,210),(101,211),(102,212),(103,157),(104,157),(105,157),(106,157),(107,157),(108,157),(109,157),(110,157),(111,157)],[(94,203),(96,202),(97,207),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,158),(105,158),(106,158),(107,158),(108,158),(109,158),(110,158)],[(95,204),(97,203),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,159),(106,159),(107,159),(108,159),(109,159)],[(96,205),(97,207),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,160),(107,160),(108,160)],[(97,205),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,216),(107,161)],[(97,207),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,216)],[(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215)],[(99,209),(100,210),(101,211),(102,212),(103,213),(104,214)],[(100,210),(101,211),(102,212),(103,213)],[(101,211),(102,212)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 111 data special 45 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<111,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 45≤a) (B : a≤45) (ab : a<b) (bc : b<c) (cn : c<111)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 111 a b) :
    special a b c=true∨CutOrSingle 111 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 111 data P (tree_support P M) data_size data_wf special rows 45 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof111_45
