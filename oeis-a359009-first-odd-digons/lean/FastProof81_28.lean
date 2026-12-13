import FastTree81

namespace A359009.FastProof81_28
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices81 FastTree81
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(62,138),(65,143),(67,146),(68,148),(69,149),(70,150),(71,110),(72,110),(73,110),(74,110),(76,110),(77,110),(78,110),(79,110),(80,110),(81,110)],[(63,139),(65,144),(67,146),(68,148),(69,149),(70,150),(71,151),(72,111),(73,111),(74,111),(75,111),(76,111),(77,111),(78,111),(79,111),(80,111)],[(63,140),(65,144),(67,146),(68,148),(69,149),(70,150),(71,151),(72,152),(73,112),(74,112),(75,112),(76,112),(77,112),(78,112),(79,112)],[(64,141),(66,145),(68,147),(69,149),(70,150),(71,151),(72,152),(73,153),(74,113),(75,113),(76,113),(77,113),(78,113)],[(64,142),(66,145),(68,147),(69,149),(70,150),(71,151),(72,152),(73,153),(74,154),(75,114),(76,114),(77,114)],[(65,143),(67,146),(69,148),(70,150),(71,151),(72,152),(73,153),(74,154),(75,155),(76,115)],[(66,144),(68,147),(69,149),(70,150),(71,151),(72,152),(73,153),(74,154),(75,155)],[(66,145),(68,147),(69,149),(70,150),(71,151),(72,152),(73,153),(74,154)],[(67,146),(69,148),(70,150),(71,151),(72,152),(73,153)],[(68,147),(70,149),(71,151),(72,152)],[(69,148),(70,150),(71,151)],[(70,149)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 81 data special 28 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<81,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 28≤a) (B : a≤28) (ab : a<b) (bc : b<c) (cn : c<81)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 81 a b) :
    special a b c=true∨CutOrSingle 81 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 81 data P (tree_support P M) data_size data_wf special rows 28 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof81_28
