import FastTree95
import FastReducedSigned

namespace A359009.FastProof95_39
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices95 FastTree95
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(81,174),(82,176),(83,177),(84,178),(85,179),(86,180),(87,181),(88,182),(89,135),(90,135),(91,135),(92,135),(93,135),(94,135),(95,135)],[(81,175),(82,176),(83,177),(84,178),(85,179),(86,180),(87,181),(88,182),(89,183),(90,136),(91,136),(92,136),(93,136),(94,136)],[(82,176),(83,177),(84,178),(85,179),(86,180),(87,181),(88,182),(89,183),(90,184),(91,137),(92,137),(93,137)],[(83,177),(84,178),(85,179),(86,180),(87,181),(88,182),(89,183),(90,184),(91,185),(92,138)],[(84,178),(85,179),(86,180),(87,181),(88,182),(89,183),(90,184),(91,185)],[(85,179),(86,180),(87,181),(88,182),(89,183),(90,184)],[(86,180),(87,181),(88,182),(89,183)],[(87,181),(88,182)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 95 data special 39 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<95,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 39≤a) (B : a≤39) (ab : a<b) (bc : b<c) (cn : c<95)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 95 a b) :
    special a b c=true∨CutOrSingle 95 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 95 data P (tree_support P M) data_size data_wf special rows 39 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof95_39
