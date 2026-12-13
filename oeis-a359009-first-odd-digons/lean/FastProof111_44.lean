import FastTree111
import FastReducedBool

namespace A359009.FastProof111_44
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices111 FastTree111
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(92,199),(94,199),(96,199),(97,207),(98,208),(99,209),(100,210),(101,211),(102,156),(103,156),(104,156),(105,156),(107,157),(108,156),(109,156),(110,156),(111,156)],[(92,201),(94,203),(96,200),(97,207),(98,208),(99,209),(100,210),(101,211),(102,212),(103,157),(104,157),(105,157),(106,157),(107,157),(108,157),(109,157),(110,157)],[(93,202),(95,204),(97,201),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,158),(105,158),(106,158),(107,158),(108,158),(109,158)],[(94,203),(96,205),(98,202),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,159),(106,159),(107,159),(108,159)],[(95,204),(97,203),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,160),(107,160)],[(96,205),(98,204),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,216)],[(97,205),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215)],[(97,207),(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214)],[(98,208),(99,209),(100,210),(101,211),(102,212),(103,213)],[(99,209),(100,210),(101,211),(102,212)],[(100,210),(101,211)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 111 data special 44 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<111,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 44≤a) (B : a≤44) (ab : a<b) (bc : b<c) (cn : c<111)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 111 a b) :
    special a b c=true∨CutOrSingle 111 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 111 data P (tree_support P M) data_size data_wf special rows 44 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof111_44
