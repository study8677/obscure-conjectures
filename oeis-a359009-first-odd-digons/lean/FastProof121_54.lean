import FastTree121
import FastReducedBool

namespace A359009.FastProof121_54
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices121 FastTree121
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(110,230),(111,231),(112,232),(113,233),(114,234),(115,235),(116,236),(117,176),(118,176),(119,176),(120,176),(121,176)],[(111,231),(112,232),(113,233),(114,234),(115,235),(116,236),(117,237),(118,177),(119,177),(120,177)],[(112,232),(113,233),(114,234),(115,235),(116,236),(117,237),(118,238),(119,178)],[(113,233),(114,234),(115,235),(116,236),(117,237),(118,238)],[(114,234),(115,235),(116,236),(117,237)],[(115,235),(116,236)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 121 data special 54 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<121,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 54≤a) (B : a≤54) (ab : a<b) (bc : b<c) (cn : c<121)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 121 a b) :
    special a b c=true∨CutOrSingle 121 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 121 data P (tree_support P M) data_size data_wf special rows 54 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof121_54
