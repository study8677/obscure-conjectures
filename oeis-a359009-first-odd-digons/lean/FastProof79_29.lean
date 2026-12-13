import FastTree79

namespace A359009.FastProof79_29
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices79 FastTree79
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(62,138),(64,141),(66,143),(67,145),(68,146),(69,147),(70,148),(71,109),(72,109),(73,109),(74,109),(75,109),(76,109),(77,109),(78,109),(79,109)],[(63,139),(65,142),(66,144),(67,145),(68,146),(69,147),(70,148),(71,149),(72,110),(73,110),(74,110),(75,110),(76,110),(77,110),(78,110)],[(64,140),(66,143),(67,145),(68,146),(69,147),(70,148),(71,149),(72,150),(73,111),(74,111),(75,111),(76,111),(77,111)],[(64,141),(66,143),(67,145),(68,146),(69,147),(70,148),(71,149),(72,150),(73,151),(74,112),(75,112),(76,112)],[(65,142),(67,144),(68,146),(69,147),(70,148),(71,149),(72,150),(73,151),(74,152),(75,113)],[(66,143),(67,145),(68,146),(69,147),(70,148),(71,149),(72,150),(73,151),(74,152)],[(67,144),(68,146),(69,147),(70,148),(71,149),(72,150),(73,151)],[(68,145),(69,147),(70,148),(71,149),(72,150)],[(68,146),(69,147),(70,148),(71,149)],[(69,147),(70,148)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 79 data special 29 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<79,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 29≤a) (B : a≤29) (ab : a<b) (bc : b<c) (cn : c<79)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 79 a b) :
    special a b c=true∨CutOrSingle 79 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 79 data P (tree_support P M) data_size data_wf special rows 29 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof79_29
