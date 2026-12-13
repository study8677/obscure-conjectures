import FastTree79

namespace A359009.FastProof79_26
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices79 FastTree79
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(58,132),(62,137),(64,141),(65,143),(66,144),(67,145),(68,106),(69,106),(70,106),(72,106),(74,106),(75,106),(76,106),(77,106),(78,106),(79,106)],[(59,133),(62,138),(64,141),(65,143),(66,144),(67,145),(68,146),(69,107),(70,107),(71,107),(72,107),(74,107),(75,107),(76,107),(77,107),(78,107)],[(60,134),(63,139),(65,142),(66,144),(67,145),(68,146),(69,147),(70,108),(71,108),(72,108),(73,108),(74,108),(75,108),(76,108),(77,108)],[(61,135),(64,140),(66,143),(67,145),(68,146),(69,147),(70,148),(71,109),(72,109),(73,109),(74,109),(75,109),(76,109)],[(62,136),(64,141),(66,143),(67,145),(68,146),(69,147),(70,148),(71,149),(72,110),(73,110),(74,110),(75,110)],[(62,137),(64,141),(66,143),(67,145),(68,146),(69,147),(70,148),(71,149),(72,150),(73,111),(74,111)],[(63,138),(65,142),(67,144),(68,146),(69,147),(70,148),(71,149),(72,150),(73,151)],[(63,139),(65,142),(67,144),(68,146),(69,147),(70,148),(71,149),(72,150)],[(64,140),(66,143),(68,145),(69,147),(70,148),(71,149)],[(65,141),(67,144),(68,146),(69,147),(70,148)],[(65,142),(67,144),(68,146),(69,147)],[(66,143),(68,145)],[(67,144)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 79 data special 26 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<79,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 26≤a) (B : a≤26) (ab : a<b) (bc : b<c) (cn : c<79)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 79 a b) :
    special a b c=true∨CutOrSingle 79 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 79 data P (tree_support P M) data_size data_wf special rows 26 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof79_26
