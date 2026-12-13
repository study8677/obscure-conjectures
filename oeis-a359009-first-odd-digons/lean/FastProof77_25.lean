import FastTree77

namespace A359009.FastProof77_25
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices77 FastTree77
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(56,128),(60,133),(62,137),(63,139),(64,140),(65,141),(66,103),(67,103),(68,103),(70,103),(72,103),(73,103),(74,103),(75,103),(76,103),(77,103)],[(57,129),(60,134),(62,137),(63,139),(64,140),(65,141),(66,142),(67,104),(68,104),(69,104),(70,104),(72,104),(73,104),(74,104),(75,104),(76,104)],[(58,130),(61,135),(63,138),(64,140),(65,141),(66,142),(67,143),(68,105),(69,105),(70,105),(71,105),(72,105),(73,105),(74,105),(75,105)],[(59,131),(62,136),(64,139),(65,141),(66,142),(67,143),(68,144),(69,106),(70,106),(71,106),(72,106),(73,106),(74,106)],[(60,132),(62,137),(64,139),(65,141),(66,142),(67,143),(68,144),(69,145),(70,107),(71,107),(72,107),(73,107)],[(60,133),(63,137),(65,140),(66,142),(67,143),(68,144),(69,145),(70,146),(71,108),(72,108)],[(61,134),(63,138),(65,140),(66,142),(67,143),(68,144),(69,145),(70,146),(71,147)],[(61,135),(63,138),(65,140),(66,142),(67,143),(68,144),(69,145),(70,146)],[(62,136),(64,139),(66,141),(67,143),(68,144),(69,145)],[(63,137),(65,140),(66,142),(67,143),(68,144)],[(63,138),(65,140),(66,142),(67,143)],[(64,139),(66,141)],[(65,140)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 77 data special 25 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<77,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 25≤a) (B : a≤25) (ab : a<b) (bc : b<c) (cn : c<77)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 77 a b) :
    special a b c=true∨CutOrSingle 77 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 77 data P (tree_support P M) data_size data_wf special rows 25 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof77_25
