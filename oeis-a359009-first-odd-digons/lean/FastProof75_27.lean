import FastTree75
import FastReducedBool

namespace A359009.FastProof75_27
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices75 FastTree75
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(59,130),(62,129),(64,129),(65,139),(66,140),(67,103),(68,103),(69,103),(70,103),(71,103),(72,103),(73,103),(74,103),(75,103)],[(60,130),(62,130),(64,130),(65,139),(66,140),(67,141),(68,104),(69,104),(70,104),(71,104),(72,104),(73,104),(74,104)],[(60,132),(62,135),(64,131),(65,139),(66,140),(67,141),(68,142),(69,105),(70,105),(71,105),(72,105),(73,105)],[(61,133),(63,136),(65,132),(66,140),(67,141),(68,142),(69,143),(70,106),(71,106),(72,106)],[(62,133),(64,133),(66,133),(67,141),(68,142),(69,143),(70,144),(71,107)],[(62,135),(64,137),(66,134),(67,141),(68,142),(69,143),(70,144)],[(63,136),(65,135),(66,140),(67,141),(68,142),(69,143)],[(64,137),(66,136),(67,141),(68,142)],[(65,137),(66,140),(67,141)],[(65,139),(66,140)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 75 data special 27 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<75,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 27≤a) (B : a≤27) (ab : a<b) (bc : b<c) (cn : c<75)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 75 a b) :
    special a b c=true∨CutOrSingle 75 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 75 data P (tree_support P M) data_size data_wf special rows 27 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof75_27
