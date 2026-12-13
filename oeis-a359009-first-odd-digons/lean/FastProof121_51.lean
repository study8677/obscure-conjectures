import FastTree121
import FastReducedBool

namespace A359009.FastProof121_51
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices121 FastTree121
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(104,224),(105,225),(106,226),(107,227),(108,228),(109,229),(110,230),(111,231),(112,232),(113,233),(114,173),(115,173),(116,173),(117,173),(118,173),(119,173),(120,173),(121,173)],[(105,225),(106,226),(107,227),(108,228),(109,229),(110,230),(111,231),(112,232),(113,233),(114,234),(115,174),(116,174),(117,174),(118,174),(119,174),(120,174)],[(106,226),(107,227),(108,228),(109,229),(110,230),(111,231),(112,232),(113,233),(114,234),(115,235),(116,175),(117,175),(118,175),(119,175)],[(107,227),(108,228),(109,229),(110,230),(111,231),(112,232),(113,233),(114,234),(115,235),(116,236),(117,176),(118,176)],[(108,228),(109,229),(110,230),(111,231),(112,232),(113,233),(114,234),(115,235),(116,236),(117,237)],[(109,229),(110,230),(111,231),(112,232),(113,233),(114,234),(115,235),(116,236)],[(110,230),(111,231),(112,232),(113,233),(114,234),(115,235)],[(111,231),(112,232),(113,233),(114,234)],[(112,232),(113,233)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 121 data special 51 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<121,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 51≤a) (B : a≤51) (ab : a<b) (bc : b<c) (cn : c<121)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 121 a b) :
    special a b c=true∨CutOrSingle 121 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 121 data P (tree_support P M) data_size data_wf special rows 51 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof121_51
