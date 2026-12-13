import FastTree99
import FastReducedFactored

namespace A359009.FastProof99_42
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices99 FastTree99
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(86,184),(87,185),(88,186),(89,187),(90,188),(91,189),(92,190),(93,191),(94,142),(95,142),(96,142),(97,142),(98,142),(99,142)],[(87,185),(88,186),(89,187),(90,188),(91,189),(92,190),(93,191),(94,192),(95,143),(96,143),(97,143),(98,143)],[(88,186),(89,187),(90,188),(91,189),(92,190),(93,191),(94,192),(95,193),(96,144),(97,144)],[(89,187),(90,188),(91,189),(92,190),(93,191),(94,192),(95,193),(96,194)],[(90,188),(91,189),(92,190),(93,191),(94,192),(95,193)],[(91,189),(92,190),(93,191),(94,192)],[(92,190),(93,191)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 99 data special 42 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<99,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 42≤a) (B : a≤42) (ab : a<b) (bc : b<c) (cn : c<99)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 99 a b) :
    special a b c=true∨CutOrSingle 99 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 99 data P (tree_support P M) data_size data_wf special rows 42 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof99_42
