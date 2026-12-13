import FastTree71
import FastReducedBool

namespace A359009.FastProof71_30
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices71 FastTree71
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(62,132),(63,133),(64,134),(65,135),(66,136),(67,137),(68,102),(69,102),(70,102),(71,102)],[(63,133),(64,134),(65,135),(66,136),(67,137),(68,138),(69,103),(70,103)],[(64,134),(65,135),(66,136),(67,137),(68,138),(69,139)],[(65,135),(66,136),(67,137),(68,138)],[(66,136),(67,137)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 71 data special 30 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<71,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 30≤a) (B : a≤30) (ab : a<b) (bc : b<c) (cn : c<71)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 71 a b) :
    special a b c=true∨CutOrSingle 71 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 71 data P (tree_support P M) data_size data_wf special rows 30 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof71_30
