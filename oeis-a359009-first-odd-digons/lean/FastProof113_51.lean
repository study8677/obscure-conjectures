import FastTree113
import FastReducedBool

namespace A359009.FastProof113_51
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices113 FastTree113
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(104,216),(105,217),(106,218),(107,219),(108,220),(109,221),(110,165),(111,165),(112,165),(113,165)],[(105,217),(106,218),(107,219),(108,220),(109,221),(110,222),(111,166),(112,166)],[(106,218),(107,219),(108,220),(109,221),(110,222),(111,223)],[(107,219),(108,220),(109,221),(110,222)],[(108,220),(109,221)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 113 data special 51 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<113,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 51≤a) (B : a≤51) (ab : a<b) (bc : b<c) (cn : c<113)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 113 a b) :
    special a b c=true∨CutOrSingle 113 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 113 data P (tree_support P M) data_size data_wf special rows 51 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof113_51
