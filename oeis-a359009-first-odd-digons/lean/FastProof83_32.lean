import FastTree83

namespace A359009.FastProof83_32
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices83 FastTree83
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(67,148),(69,150),(70,152),(71,153),(72,154),(73,155),(74,156),(75,157),(76,116),(77,116),(78,116),(79,116),(80,116),(81,116),(82,116),(83,116)],[(68,149),(70,151),(71,153),(72,154),(73,155),(74,156),(75,157),(76,158),(77,117),(78,117),(79,117),(80,117),(81,117),(82,117)],[(69,150),(70,152),(71,153),(72,154),(73,155),(74,156),(75,157),(76,158),(77,159),(78,118),(79,118),(80,118),(81,118)],[(70,151),(71,153),(72,154),(73,155),(74,156),(75,157),(76,158),(77,159),(78,160),(79,119),(80,119)],[(71,152),(72,154),(73,155),(74,156),(75,157),(76,158),(77,159),(78,160),(79,161)],[(71,153),(72,154),(73,155),(74,156),(75,157),(76,158),(77,159),(78,160)],[(72,154),(73,155),(74,156),(75,157),(76,158),(77,159)],[(73,155),(74,156),(75,157),(76,158)],[(74,156),(75,157)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 83 data special 32 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<83,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 32≤a) (B : a≤32) (ab : a<b) (bc : b<c) (cn : c<83)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 83 a b) :
    special a b c=true∨CutOrSingle 83 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 83 data P (tree_support P M) data_size data_wf special rows 32 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof83_32
