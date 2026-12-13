import FastTree81

namespace A359009.FastProof81_32
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices81 FastTree81
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(67,146),(68,148),(69,149),(70,150),(71,151),(72,152),(73,153),(74,154),(75,114),(76,114),(77,114),(78,114),(79,114),(80,114),(81,114)],[(68,147),(69,149),(70,150),(71,151),(72,152),(73,153),(74,154),(75,155),(76,115),(77,115),(78,115),(79,115),(80,115)],[(69,148),(70,150),(71,151),(72,152),(73,153),(74,154),(75,155),(76,156),(77,116),(78,116),(79,116)],[(69,149),(70,150),(71,151),(72,152),(73,153),(74,154),(75,155),(76,156),(77,157),(78,117)],[(70,150),(71,151),(72,152),(73,153),(74,154),(75,155),(76,156),(77,157)],[(71,151),(72,152),(73,153),(74,154),(75,155),(76,156)],[(72,152),(73,153),(74,154),(75,155)],[(73,153),(74,154)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 81 data special 32 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<81,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 32≤a) (B : a≤32) (ab : a<b) (bc : b<c) (cn : c<81)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 81 a b) :
    special a b c=true∨CutOrSingle 81 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 81 data P (tree_support P M) data_size data_wf special rows 32 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof81_32
