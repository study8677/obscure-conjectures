import FastTree113
import FastReducedBool

namespace A359009.FastProof113_47
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices113 FastTree113
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(97,208),(98,210),(99,211),(100,212),(101,213),(102,214),(103,215),(104,216),(105,217),(106,161),(107,161),(108,161),(109,161),(110,161),(111,161),(112,161),(113,161)],[(98,208),(99,211),(100,212),(101,213),(102,214),(103,215),(104,216),(105,217),(106,218),(107,162),(108,162),(109,162),(110,162),(111,162),(112,162)],[(98,210),(99,211),(100,212),(101,213),(102,214),(103,215),(104,216),(105,217),(106,218),(107,219),(108,163),(109,163),(110,163),(111,163)],[(99,211),(100,212),(101,213),(102,214),(103,215),(104,216),(105,217),(106,218),(107,219),(108,220),(109,164),(110,164)],[(100,212),(101,213),(102,214),(103,215),(104,216),(105,217),(106,218),(107,219),(108,220),(109,221)],[(101,213),(102,214),(103,215),(104,216),(105,217),(106,218),(107,219),(108,220)],[(102,214),(103,215),(104,216),(105,217),(106,218),(107,219)],[(103,215),(104,216),(105,217),(106,218)],[(104,216),(105,217)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 113 data special 47 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<113,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 47≤a) (B : a≤47) (ab : a<b) (bc : b<c) (cn : c<113)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 113 a b) :
    special a b c=true∨CutOrSingle 113 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 113 data P (tree_support P M) data_size data_wf special rows 47 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof113_47
