import FastTree111
import FastReducedBool

namespace A359009.FastProof111_48
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices111 FastTree111
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(98,208),(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,160),(107,160),(108,160),(109,160),(110,160),(111,160)],[(99,209),(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,216),(107,161),(108,161),(109,161),(110,161)],[(100,210),(101,211),(102,212),(103,213),(104,214),(105,215),(106,216),(107,217),(108,162),(109,162)],[(101,211),(102,212),(103,213),(104,214),(105,215),(106,216),(107,217),(108,218)],[(102,212),(103,213),(104,214),(105,215),(106,216),(107,217)],[(103,213),(104,214),(105,215),(106,216)],[(104,214),(105,215)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 111 data special 48 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<111,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 48≤a) (B : a≤48) (ab : a<b) (bc : b<c) (cn : c<111)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 111 a b) :
    special a b c=true∨CutOrSingle 111 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 111 data P (tree_support P M) data_size data_wf special rows 48 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof111_48
