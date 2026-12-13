import FastTree117
import FastReducedBool

namespace A359009.FastProof117_53
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices117 FastTree117
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(108,224),(109,225),(110,226),(111,227),(112,228),(113,229),(114,171),(115,171),(116,171),(117,171)],[(109,225),(110,226),(111,227),(112,228),(113,229),(114,230),(115,172),(116,172)],[(110,226),(111,227),(112,228),(113,229),(114,230),(115,231)],[(111,227),(112,228),(113,229),(114,230)],[(112,228),(113,229)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 117 data special 53 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<117,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 53≤a) (B : a≤53) (ab : a<b) (bc : b<c) (cn : c<117)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 117 a b) :
    special a b c=true∨CutOrSingle 117 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 117 data P (tree_support P M) data_size data_wf special rows 53 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof117_53
