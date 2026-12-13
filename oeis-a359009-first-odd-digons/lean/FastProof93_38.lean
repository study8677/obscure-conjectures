import FastTree93
import FastReducedSigned

namespace A359009.FastProof93_38
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices93 FastTree93
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(79,170),(80,172),(81,173),(82,174),(83,175),(84,176),(85,177),(86,178),(87,132),(88,132),(89,132),(90,132),(91,132),(92,132),(93,132)],[(79,171),(80,172),(81,173),(82,174),(83,175),(84,176),(85,177),(86,178),(87,179),(88,133),(89,133),(90,133),(91,133),(92,133)],[(80,172),(81,173),(82,174),(83,175),(84,176),(85,177),(86,178),(87,179),(88,180),(89,134),(90,134),(91,134)],[(81,173),(82,174),(83,175),(84,176),(85,177),(86,178),(87,179),(88,180),(89,181),(90,135)],[(82,174),(83,175),(84,176),(85,177),(86,178),(87,179),(88,180),(89,181)],[(83,175),(84,176),(85,177),(86,178),(87,179),(88,180)],[(84,176),(85,177),(86,178),(87,179)],[(85,177),(86,178)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 93 data special 38 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<93,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 38≤a) (B : a≤38) (ab : a<b) (bc : b<c) (cn : c<93)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 93 a b) :
    special a b c=true∨CutOrSingle 93 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 93 data P (tree_support P M) data_size data_wf special rows 38 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof93_38
