import FastTree119
import FastReducedBool

namespace A359009.FastProof119_49
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices119 FastTree119
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(101,218),(103,217),(104,222),(105,223),(106,224),(107,225),(108,226),(109,227),(110,228),(111,169),(112,169),(113,169),(114,169),(115,169),(116,169),(117,169),(118,169),(119,169)],[(102,219),(104,218),(105,223),(106,224),(107,225),(108,226),(109,227),(110,228),(111,229),(112,170),(113,170),(114,170),(115,170),(116,170),(117,170),(118,170)],[(103,220),(104,222),(105,223),(106,224),(107,225),(108,226),(109,227),(110,228),(111,229),(112,230),(113,171),(114,171),(115,171),(116,171),(117,171)],[(103,221),(104,222),(105,223),(106,224),(107,225),(108,226),(109,227),(110,228),(111,229),(112,230),(113,231),(114,172),(115,172),(116,172)],[(104,222),(105,223),(106,224),(107,225),(108,226),(109,227),(110,228),(111,229),(112,230),(113,231),(114,232),(115,173)],[(105,223),(106,224),(107,225),(108,226),(109,227),(110,228),(111,229),(112,230),(113,231),(114,232)],[(106,224),(107,225),(108,226),(109,227),(110,228),(111,229),(112,230),(113,231)],[(107,225),(108,226),(109,227),(110,228),(111,229),(112,230)],[(108,226),(109,227),(110,228),(111,229)],[(109,227),(110,228)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 119 data special 49 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<119,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 49≤a) (B : a≤49) (ab : a<b) (bc : b<c) (cn : c<119)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 119 a b) :
    special a b c=true∨CutOrSingle 119 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 119 data P (tree_support P M) data_size data_wf special rows 49 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof119_49
