import FastTree115
import FastReducedBool

namespace A359009.FastProof115_50
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices115 FastTree115
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(102,216),(103,217),(104,218),(105,219),(106,220),(107,221),(108,222),(109,223),(110,166),(111,166),(112,166),(113,166),(114,166),(115,166)],[(103,217),(104,218),(105,219),(106,220),(107,221),(108,222),(109,223),(110,224),(111,167),(112,167),(113,167),(114,167)],[(104,218),(105,219),(106,220),(107,221),(108,222),(109,223),(110,224),(111,225),(112,168),(113,168)],[(105,219),(106,220),(107,221),(108,222),(109,223),(110,224),(111,225),(112,226)],[(106,220),(107,221),(108,222),(109,223),(110,224),(111,225)],[(107,221),(108,222),(109,223),(110,224)],[(108,222),(109,223)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 115 data special 50 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<115,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 50≤a) (B : a≤50) (ab : a<b) (bc : b<c) (cn : c<115)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 115 a b) :
    special a b c=true∨CutOrSingle 115 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 115 data P (tree_support P M) data_size data_wf special rows 50 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof115_50
