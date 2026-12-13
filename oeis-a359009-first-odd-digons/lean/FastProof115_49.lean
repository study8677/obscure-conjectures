import FastTree115
import FastReducedBool

namespace A359009.FastProof115_49
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices115 FastTree115
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(100,214),(101,215),(102,216),(103,217),(104,218),(105,219),(106,220),(107,221),(108,222),(109,165),(110,165),(111,165),(112,165),(113,165),(114,165),(115,165)],[(101,215),(102,216),(103,217),(104,218),(105,219),(106,220),(107,221),(108,222),(109,223),(110,166),(111,166),(112,166),(113,166),(114,166)],[(102,216),(103,217),(104,218),(105,219),(106,220),(107,221),(108,222),(109,223),(110,224),(111,167),(112,167),(113,167)],[(103,217),(104,218),(105,219),(106,220),(107,221),(108,222),(109,223),(110,224),(111,225),(112,168)],[(104,218),(105,219),(106,220),(107,221),(108,222),(109,223),(110,224),(111,225)],[(105,219),(106,220),(107,221),(108,222),(109,223),(110,224)],[(106,220),(107,221),(108,222),(109,223)],[(107,221),(108,222)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 115 data special 49 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<115,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 49≤a) (B : a≤49) (ab : a<b) (bc : b<c) (cn : c<115)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 115 a b) :
    special a b c=true∨CutOrSingle 115 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 115 data P (tree_support P M) data_size data_wf special rows 49 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof115_49
