import FastTree97
import FastReducedFactored

namespace A359009.FastProof97_35
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices97 FastTree97
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(76,168),(78,173),(80,175),(81,177),(82,178),(83,179),(84,180),(85,181),(86,133),(87,133),(88,133),(90,133),(92,133),(93,133),(94,133),(95,133),(96,133),(97,133)],[(76,169),(79,173),(81,176),(82,178),(83,179),(84,180),(85,181),(86,182),(87,134),(88,134),(89,134),(90,134),(92,134),(93,134),(94,134),(95,134),(96,134)],[(77,170),(79,174),(81,176),(82,178),(83,179),(84,180),(85,181),(86,182),(87,183),(88,135),(89,135),(90,135),(91,135),(92,135),(93,135),(94,135),(95,135)],[(78,171),(80,175),(82,177),(83,179),(84,180),(85,181),(86,182),(87,183),(88,184),(89,136),(90,136),(91,136),(92,136),(93,136),(94,136)],[(78,172),(80,175),(82,177),(83,179),(84,180),(85,181),(86,182),(87,183),(88,184),(89,185),(90,137),(91,137),(92,137),(93,137)],[(79,173),(81,176),(83,178),(84,180),(85,181),(86,182),(87,183),(88,184),(89,185),(90,186),(91,138),(92,138)],[(80,174),(82,177),(83,179),(84,180),(85,181),(86,182),(87,183),(88,184),(89,185),(90,186),(91,187)],[(80,175),(82,177),(84,179),(85,181),(86,182),(87,183),(88,184),(89,185),(90,186)],[(81,176),(83,178),(84,180),(85,181),(86,182),(87,183),(88,184),(89,185)],[(82,177),(84,179),(85,181),(86,182),(87,183),(88,184)],[(83,178),(84,180),(85,181),(86,182),(87,183)],[(84,179),(85,181),(86,182)],[(85,180)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 97 data special 35 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<97,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 35≤a) (B : a≤35) (ab : a<b) (bc : b<c) (cn : c<97)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 97 a b) :
    special a b c=true∨CutOrSingle 97 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 97 data P (tree_support P M) data_size data_wf special rows 35 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof97_35
