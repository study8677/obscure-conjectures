import FastTree85

namespace A359009.FastProof85_29
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices85 FastTree85
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(64,144),(67,149),(69,152),(70,154),(71,155),(72,156),(73,157),(74,115),(75,115),(76,115),(78,115),(80,115),(81,115),(82,115),(83,115),(84,115),(85,115)],[(65,145),(68,150),(70,153),(71,155),(72,156),(73,157),(74,158),(75,116),(76,116),(77,116),(78,116),(80,116),(81,116),(82,116),(83,116),(84,116)],[(66,146),(69,151),(71,154),(72,156),(73,157),(74,158),(75,159),(76,117),(77,117),(78,117),(79,117),(80,117),(81,117),(82,117),(83,117)],[(67,147),(69,152),(71,154),(72,156),(73,157),(74,158),(75,159),(76,160),(77,118),(78,118),(79,118),(80,118),(81,118),(82,118)],[(67,148),(69,152),(71,154),(72,156),(73,157),(74,158),(75,159),(76,160),(77,161),(78,119),(79,119),(80,119),(81,119)],[(68,149),(70,153),(72,155),(73,157),(74,158),(75,159),(76,160),(77,161),(78,162),(79,120),(80,120)],[(68,150),(70,153),(72,155),(73,157),(74,158),(75,159),(76,160),(77,161),(78,162),(79,163)],[(69,151),(71,154),(73,156),(74,158),(75,159),(76,160),(77,161),(78,162)],[(70,152),(72,155),(73,157),(74,158),(75,159),(76,160),(77,161)],[(70,153),(72,155),(73,157),(74,158),(75,159),(76,160)],[(71,154),(73,156),(74,158),(75,159)],[(72,155),(74,157)],[(73,156)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 85 data special 29 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<85,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 29≤a) (B : a≤29) (ab : a<b) (bc : b<c) (cn : c<85)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 85 a b) :
    special a b c=true∨CutOrSingle 85 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 85 data P (tree_support P M) data_size data_wf special rows 29 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof85_29
