import FastTree91
import FastReducedSigned

namespace A359009.FastProof91_40
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices91 FastTree91
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(82,172),(83,173),(84,174),(85,175),(86,176),(87,177),(88,132),(89,132),(90,132),(91,132)],[(83,173),(84,174),(85,175),(86,176),(87,177),(88,178),(89,133),(90,133)],[(84,174),(85,175),(86,176),(87,177),(88,178),(89,179)],[(85,175),(86,176),(87,177),(88,178)],[(86,176),(87,177)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 91 data special 40 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<91,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 40≤a) (B : a≤40) (ab : a<b) (bc : b<c) (cn : c<91)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 91 a b) :
    special a b c=true∨CutOrSingle 91 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 91 data P (tree_support P M) data_size data_wf special rows 40 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof91_40
