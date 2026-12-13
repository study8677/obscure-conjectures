import FastTree83

namespace A359009.FastProof83_28
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices83 FastTree83
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(62,140),(65,145),(67,148),(68,150),(69,151),(70,152),(71,153),(72,112),(73,112),(74,112),(76,112),(78,112),(79,112),(80,112),(81,112),(82,112),(83,112)],[(63,141),(66,146),(68,149),(69,151),(70,152),(71,153),(72,154),(73,113),(74,113),(75,113),(76,113),(78,113),(79,113),(80,113),(81,113),(82,113)],[(64,142),(67,147),(69,150),(70,152),(71,153),(72,154),(73,155),(74,114),(75,114),(76,114),(77,114),(78,114),(79,114),(80,114),(81,114)],[(65,143),(67,148),(69,150),(70,152),(71,153),(72,154),(73,155),(74,156),(75,115),(76,115),(77,115),(78,115),(79,115),(80,115)],[(65,144),(68,148),(70,151),(71,153),(72,154),(73,155),(74,156),(75,157),(76,116),(77,116),(78,116),(79,116)],[(66,145),(68,149),(70,151),(71,153),(72,154),(73,155),(74,156),(75,157),(76,158),(77,117),(78,117)],[(66,146),(68,149),(70,151),(71,153),(72,154),(73,155),(74,156),(75,157),(76,158),(77,159)],[(67,147),(69,150),(71,152),(72,154),(73,155),(74,156),(75,157),(76,158)],[(68,148),(70,151),(71,153),(72,154),(73,155),(74,156),(75,157)],[(68,149),(70,151),(71,153),(72,154),(73,155),(74,156)],[(69,150),(71,152),(72,154),(73,155)],[(70,151),(72,153)],[(71,152)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 83 data special 28 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<83,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 28≤a) (B : a≤28) (ab : a<b) (bc : b<c) (cn : c<83)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 83 a b) :
    special a b c=true∨CutOrSingle 83 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 83 data P (tree_support P M) data_size data_wf special rows 28 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof83_28
