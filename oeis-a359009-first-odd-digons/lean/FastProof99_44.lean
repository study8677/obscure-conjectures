import FastTree99
import FastReducedFactored

namespace A359009.FastProof99_44
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices99 FastTree99
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(90,188),(91,189),(92,190),(93,191),(94,192),(95,193),(96,144),(97,144),(98,144),(99,144)],[(91,189),(92,190),(93,191),(94,192),(95,193),(96,194),(97,145),(98,145)],[(92,190),(93,191),(94,192),(95,193),(96,194),(97,195)],[(93,191),(94,192),(95,193),(96,194)],[(94,192),(95,193)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 99 data special 44 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<99,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 44≤a) (B : a≤44) (ab : a<b) (bc : b<c) (cn : c<99)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 99 a b) :
    special a b c=true∨CutOrSingle 99 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 99 data P (tree_support P M) data_size data_wf special rows 44 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof99_44
