import FastTree95
import FastReducedSigned

namespace A359009.FastProof95_36
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices95 FastTree95
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(76,168),(78,171),(80,173),(81,175),(82,176),(83,177),(84,178),(85,179),(86,132),(87,132),(88,132),(89,132),(90,132),(91,132),(92,132),(93,132),(94,132),(95,132)],[(77,169),(79,172),(80,174),(81,175),(82,176),(83,177),(84,178),(85,179),(86,180),(87,133),(88,133),(89,133),(90,133),(91,133),(92,133),(93,133),(94,133)],[(78,170),(80,173),(81,175),(82,176),(83,177),(84,178),(85,179),(86,180),(87,181),(88,134),(89,134),(90,134),(91,134),(92,134),(93,134)],[(78,171),(80,173),(81,175),(82,176),(83,177),(84,178),(85,179),(86,180),(87,181),(88,182),(89,135),(90,135),(91,135),(92,135)],[(79,172),(81,174),(82,176),(83,177),(84,178),(85,179),(86,180),(87,181),(88,182),(89,183),(90,136),(91,136)],[(80,173),(82,175),(83,177),(84,178),(85,179),(86,180),(87,181),(88,182),(89,183),(90,184)],[(81,174),(82,176),(83,177),(84,178),(85,179),(86,180),(87,181),(88,182),(89,183)],[(82,175),(83,177),(84,178),(85,179),(86,180),(87,181),(88,182)],[(82,176),(83,177),(84,178),(85,179),(86,180),(87,181)],[(83,177),(84,178),(85,179),(86,180)],[(84,178),(85,179)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 95 data special 36 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<95,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 36≤a) (B : a≤36) (ab : a<b) (bc : b<c) (cn : c<95)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 95 a b) :
    special a b c=true∨CutOrSingle 95 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 95 data P (tree_support P M) data_size data_wf special rows 36 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof95_36
