import FastTree99
import FastReducedFactored

namespace A359009.FastProof99_39
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices99 FastTree99
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(81,178),(83,180),(84,182),(85,183),(86,184),(87,185),(88,186),(89,187),(90,188),(91,139),(92,139),(93,139),(94,139),(95,139),(96,139),(97,139),(98,139),(99,139)],[(82,179),(84,181),(85,183),(86,184),(87,185),(88,186),(89,187),(90,188),(91,189),(92,140),(93,140),(94,140),(95,140),(96,140),(97,140),(98,140)],[(83,180),(85,182),(86,184),(87,185),(88,186),(89,187),(90,188),(91,189),(92,190),(93,141),(94,141),(95,141),(96,141),(97,141)],[(84,181),(85,183),(86,184),(87,185),(88,186),(89,187),(90,188),(91,189),(92,190),(93,191),(94,142),(95,142),(96,142)],[(85,182),(86,184),(87,185),(88,186),(89,187),(90,188),(91,189),(92,190),(93,191),(94,192),(95,143)],[(85,183),(86,184),(87,185),(88,186),(89,187),(90,188),(91,189),(92,190),(93,191),(94,192)],[(86,184),(87,185),(88,186),(89,187),(90,188),(91,189),(92,190),(93,191)],[(87,185),(88,186),(89,187),(90,188),(91,189),(92,190)],[(88,186),(89,187),(90,188),(91,189)],[(89,187),(90,188)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 99 data special 39 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<99,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 39≤a) (B : a≤39) (ab : a<b) (bc : b<c) (cn : c<99)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 99 a b) :
    special a b c=true∨CutOrSingle 99 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 99 data P (tree_support P M) data_size data_wf special rows 39 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof99_39
