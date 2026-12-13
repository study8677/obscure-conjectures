import FastTree79

namespace A359009.FastProof79_25
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices79 FastTree79
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(57,130),(61,136),(63,140),(64,142),(65,143),(66,144),(67,105),(68,105),(69,105),(71,105),(73,105),(75,105),(76,105),(77,105),(78,105),(79,105)],[(58,131),(62,137),(64,141),(65,143),(66,144),(67,145),(68,106),(69,106),(70,106),(72,106),(74,106),(75,106),(76,106),(77,106),(78,106)],[(58,132),(62,137),(64,141),(65,143),(66,144),(67,145),(68,146),(69,107),(70,107),(71,107),(72,107),(74,107),(75,107),(76,107),(77,107)],[(59,133),(62,138),(64,141),(65,143),(66,144),(67,145),(68,146),(69,147),(70,108),(71,108),(72,108),(73,108),(74,108),(75,108),(76,108)],[(60,134),(63,139),(65,142),(66,144),(67,145),(68,146),(69,147),(70,148),(71,109),(72,109),(73,109),(74,109),(75,109)],[(61,135),(64,140),(66,143),(67,145),(68,146),(69,147),(70,148),(71,149),(72,110),(73,110),(74,110)],[(62,136),(64,141),(66,143),(67,145),(68,146),(69,147),(70,148),(71,149),(72,150),(73,111)],[(62,137),(65,141),(67,144),(68,146),(69,147),(70,148),(71,149),(72,150)],[(63,138),(65,142),(67,144),(68,146),(69,147),(70,148),(71,149)],[(63,139),(65,142),(67,144),(68,146),(69,147),(70,148)],[(64,140),(66,143),(68,145),(69,147)],[(65,141),(67,144),(68,146)],[(65,142),(67,144)],[(66,143)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 79 data special 25 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<79,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 25≤a) (B : a≤25) (ab : a<b) (bc : b<c) (cn : c<79)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 79 a b) :
    special a b c=true∨CutOrSingle 79 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 79 data P (tree_support P M) data_size data_wf special rows 25 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof79_25
