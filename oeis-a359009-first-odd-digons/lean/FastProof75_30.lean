import FastTree75
import FastReducedBool

namespace A359009.FastProof75_30
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices75 FastTree75
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(63,136),(64,138),(65,139),(66,140),(67,141),(68,142),(69,143),(70,106),(71,106),(72,106),(73,106),(74,106),(75,106)],[(64,136),(65,139),(66,140),(67,141),(68,142),(69,143),(70,144),(71,107),(72,107),(73,107),(74,107)],[(64,138),(65,139),(66,140),(67,141),(68,142),(69,143),(70,144),(71,145),(72,108),(73,108)],[(65,139),(66,140),(67,141),(68,142),(69,143),(70,144),(71,145),(72,146)],[(66,140),(67,141),(68,142),(69,143),(70,144),(71,145)],[(67,141),(68,142),(69,143),(70,144)],[(68,142),(69,143)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 75 data special 30 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<75,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 30≤a) (B : a≤30) (ab : a<b) (bc : b<c) (cn : c<75)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 75 a b) :
    special a b c=true∨CutOrSingle 75 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 75 data P (tree_support P M) data_size data_wf special rows 30 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof75_30
