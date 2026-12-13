import FastTree75
import FastReducedBool

namespace A359009.FastProof75_28
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices75 FastTree75
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(60,132),(62,135),(64,131),(65,139),(66,140),(67,141),(68,104),(69,104),(70,104),(71,104),(72,104),(73,104),(74,104),(75,104)],[(61,133),(63,136),(65,132),(66,140),(67,141),(68,142),(69,105),(70,105),(71,105),(72,105),(73,105),(74,105)],[(61,134),(63,136),(65,133),(66,140),(67,141),(68,142),(69,143),(70,106),(71,106),(72,106),(73,106)],[(62,135),(64,134),(65,139),(66,140),(67,141),(68,142),(69,143),(70,144),(71,107),(72,107)],[(63,136),(65,135),(66,140),(67,141),(68,142),(69,143),(70,144),(71,145)],[(64,137),(66,136),(67,141),(68,142),(69,143),(70,144)],[(65,137),(66,140),(67,141),(68,142),(69,143)],[(65,139),(66,140),(67,141),(68,142)],[(66,140),(67,141)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 75 data special 28 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<75,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 28≤a) (B : a≤28) (ab : a<b) (bc : b<c) (cn : c<75)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 75 a b) :
    special a b c=true∨CutOrSingle 75 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 75 data P (tree_support P M) data_size data_wf special rows 28 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof75_28
