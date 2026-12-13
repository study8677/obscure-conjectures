import FastTree73
import FastReducedBool

namespace A359009.FastProof73_29
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices73 FastTree73
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(61,132),(62,134),(63,135),(64,136),(65,137),(66,138),(67,139),(68,103),(69,103),(70,103),(71,103),(72,103),(73,103)],[(62,132),(63,135),(64,136),(65,137),(66,138),(67,139),(68,140),(69,104),(70,104),(71,104),(72,104)],[(62,134),(63,135),(64,136),(65,137),(66,138),(67,139),(68,140),(69,141),(70,105),(71,105)],[(63,135),(64,136),(65,137),(66,138),(67,139),(68,140),(69,141),(70,142)],[(64,136),(65,137),(66,138),(67,139),(68,140),(69,141)],[(65,137),(66,138),(67,139),(68,140)],[(66,138),(67,139)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 73 data special 29 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<73,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 29≤a) (B : a≤29) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 73 data P (tree_support P M) data_size data_wf special rows 29 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof73_29
