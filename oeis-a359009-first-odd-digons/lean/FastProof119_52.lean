import FastTree119
import FastReducedBool

namespace A359009.FastProof119_52
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices119 FastTree119
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(106,224),(107,225),(108,226),(109,227),(110,228),(111,229),(112,230),(113,231),(114,172),(115,172),(116,172),(117,172),(118,172),(119,172)],[(107,225),(108,226),(109,227),(110,228),(111,229),(112,230),(113,231),(114,232),(115,173),(116,173),(117,173),(118,173)],[(108,226),(109,227),(110,228),(111,229),(112,230),(113,231),(114,232),(115,233),(116,174),(117,174)],[(109,227),(110,228),(111,229),(112,230),(113,231),(114,232),(115,233),(116,234)],[(110,228),(111,229),(112,230),(113,231),(114,232),(115,233)],[(111,229),(112,230),(113,231),(114,232)],[(112,230),(113,231)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 119 data special 52 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<119,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 52≤a) (B : a≤52) (ab : a<b) (bc : b<c) (cn : c<119)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 119 a b) :
    special a b c=true∨CutOrSingle 119 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 119 data P (tree_support P M) data_size data_wf special rows 52 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof119_52
