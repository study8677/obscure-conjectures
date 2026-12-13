import FastTree97
import FastReducedFactored

namespace A359009.FastProof97_39
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices97 FastTree97
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(81,176),(82,178),(83,179),(84,180),(85,181),(86,182),(87,183),(88,184),(89,185),(90,137),(91,137),(92,137),(93,137),(94,137),(95,137),(96,137),(97,137)],[(82,177),(83,179),(84,180),(85,181),(86,182),(87,183),(88,184),(89,185),(90,186),(91,138),(92,138),(93,138),(94,138),(95,138),(96,138)],[(83,178),(84,180),(85,181),(86,182),(87,183),(88,184),(89,185),(90,186),(91,187),(92,139),(93,139),(94,139),(95,139)],[(83,179),(84,180),(85,181),(86,182),(87,183),(88,184),(89,185),(90,186),(91,187),(92,188),(93,140),(94,140)],[(84,180),(85,181),(86,182),(87,183),(88,184),(89,185),(90,186),(91,187),(92,188),(93,189)],[(85,181),(86,182),(87,183),(88,184),(89,185),(90,186),(91,187),(92,188)],[(86,182),(87,183),(88,184),(89,185),(90,186),(91,187)],[(87,183),(88,184),(89,185),(90,186)],[(88,184),(89,185)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 97 data special 39 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<97,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 39≤a) (B : a≤39) (ab : a<b) (bc : b<c) (cn : c<97)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 97 a b) :
    special a b c=true∨CutOrSingle 97 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 97 data P (tree_support P M) data_size data_wf special rows 39 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof97_39
