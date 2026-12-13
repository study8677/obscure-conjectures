import FastTree79

namespace A359009.FastProof79_30
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices79 FastTree79
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(64,140),(66,143),(67,145),(68,146),(69,147),(70,148),(71,149),(72,110),(73,110),(74,110),(75,110),(76,110),(77,110),(78,110),(79,110)],[(64,141),(66,143),(67,145),(68,146),(69,147),(70,148),(71,149),(72,150),(73,111),(74,111),(75,111),(76,111),(77,111),(78,111)],[(65,142),(67,144),(68,146),(69,147),(70,148),(71,149),(72,150),(73,151),(74,112),(75,112),(76,112),(77,112)],[(66,143),(67,145),(68,146),(69,147),(70,148),(71,149),(72,150),(73,151),(74,152),(75,113),(76,113)],[(67,144),(68,146),(69,147),(70,148),(71,149),(72,150),(73,151),(74,152),(75,153)],[(67,145),(68,146),(69,147),(70,148),(71,149),(72,150),(73,151),(74,152)],[(68,146),(69,147),(70,148),(71,149),(72,150),(73,151)],[(69,147),(70,148),(71,149),(72,150)],[(70,148),(71,149)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 79 data special 30 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<79,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 30≤a) (B : a≤30) (ab : a<b) (bc : b<c) (cn : c<79)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 79 a b) :
    special a b c=true∨CutOrSingle 79 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 79 data P (tree_support P M) data_size data_wf special rows 30 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof79_30
