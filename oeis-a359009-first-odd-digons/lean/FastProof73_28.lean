import FastTree73
import FastReducedBool

namespace A359009.FastProof73_28
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices73 FastTree73
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(59,130),(61,132),(63,129),(64,136),(65,137),(66,138),(67,102),(68,102),(69,102),(70,102),(71,102),(72,102),(73,102)],[(60,131),(62,130),(63,135),(64,136),(65,137),(66,138),(67,139),(68,103),(69,103),(70,103),(71,103),(72,103)],[(61,132),(63,131),(64,136),(65,137),(66,138),(67,139),(68,140),(69,104),(70,104),(71,104)],[(62,133),(63,135),(64,136),(65,137),(66,138),(67,139),(68,140),(69,141),(70,105)],[(63,133),(64,136),(65,137),(66,138),(67,139),(68,140),(69,141)],[(63,135),(64,136),(65,137),(66,138),(67,139),(68,140)],[(64,136),(65,137),(66,138),(67,139)],[(65,137),(66,138)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 73 data special 28 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<73,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 28≤a) (B : a≤28) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 73 data P (tree_support P M) data_size data_wf special rows 28 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof73_28
