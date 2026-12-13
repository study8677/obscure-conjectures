import FastTree113
import FastReducedBool

namespace A359009.FastProof113_49
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices113 FastTree113
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(100,212),(101,213),(102,214),(103,215),(104,216),(105,217),(106,218),(107,219),(108,163),(109,163),(110,163),(111,163),(112,163),(113,163)],[(101,213),(102,214),(103,215),(104,216),(105,217),(106,218),(107,219),(108,220),(109,164),(110,164),(111,164),(112,164)],[(102,214),(103,215),(104,216),(105,217),(106,218),(107,219),(108,220),(109,221),(110,165),(111,165)],[(103,215),(104,216),(105,217),(106,218),(107,219),(108,220),(109,221),(110,222)],[(104,216),(105,217),(106,218),(107,219),(108,220),(109,221)],[(105,217),(106,218),(107,219),(108,220)],[(106,218),(107,219)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 113 data special 49 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<113,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 49≤a) (B : a≤49) (ab : a<b) (bc : b<c) (cn : c<113)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 113 a b) :
    special a b c=true∨CutOrSingle 113 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 113 data P (tree_support P M) data_size data_wf special rows 49 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof113_49
