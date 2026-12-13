import FastTree73
import FastReducedBool

namespace A359009.FastProof73_26
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices73 FastTree73
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(57,126),(60,125),(62,125),(63,135),(64,136),(65,100),(66,100),(67,100),(68,100),(69,100),(70,100),(71,100),(72,100),(73,100)],[(58,126),(60,126),(62,126),(63,135),(64,136),(65,137),(66,101),(67,101),(68,101),(69,101),(70,101),(71,101),(72,101)],[(58,128),(61,127),(63,127),(64,136),(65,137),(66,138),(67,102),(68,102),(69,102),(70,102),(71,102)],[(59,129),(61,132),(63,128),(64,136),(65,137),(66,138),(67,139),(68,103),(69,103),(70,103)],[(60,129),(62,129),(64,129),(65,137),(66,138),(67,139),(68,140),(69,104)],[(60,131),(62,133),(64,130),(65,137),(66,138),(67,139),(68,140)],[(61,132),(63,131),(65,131),(66,138),(67,139)],[(62,133),(64,132),(65,137),(66,138)],[(63,134),(65,133)],[(64,134)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 73 data special 26 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<73,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 26≤a) (B : a≤26) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 73 data P (tree_support P M) data_size data_wf special rows 26 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof73_26
