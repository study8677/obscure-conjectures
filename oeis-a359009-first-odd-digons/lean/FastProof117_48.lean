import FastTree117
import FastReducedBool

namespace A359009.FastProof117_48
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices117 FastTree117
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(99,214),(101,213),(102,218),(103,219),(104,220),(105,221),(106,222),(107,223),(108,224),(109,166),(110,166),(111,166),(112,166),(113,166),(114,166),(115,166),(116,166),(117,166)],[(100,215),(102,214),(103,219),(104,220),(105,221),(106,222),(107,223),(108,224),(109,225),(110,167),(111,167),(112,167),(113,167),(114,167),(115,167),(116,167)],[(101,216),(102,218),(103,219),(104,220),(105,221),(106,222),(107,223),(108,224),(109,225),(110,226),(111,168),(112,168),(113,168),(114,168),(115,168)],[(102,216),(103,219),(104,220),(105,221),(106,222),(107,223),(108,224),(109,225),(110,226),(111,227),(112,169),(113,169),(114,169)],[(102,218),(103,219),(104,220),(105,221),(106,222),(107,223),(108,224),(109,225),(110,226),(111,227),(112,228),(113,170)],[(103,219),(104,220),(105,221),(106,222),(107,223),(108,224),(109,225),(110,226),(111,227),(112,228)],[(104,220),(105,221),(106,222),(107,223),(108,224),(109,225),(110,226),(111,227)],[(105,221),(106,222),(107,223),(108,224),(109,225),(110,226)],[(106,222),(107,223),(108,224),(109,225)],[(107,223),(108,224)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 117 data special 48 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<117,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 48≤a) (B : a≤48) (ab : a<b) (bc : b<c) (cn : c<117)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 117 a b) :
    special a b c=true∨CutOrSingle 117 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 117 data P (tree_support P M) data_size data_wf special rows 48 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof117_48
