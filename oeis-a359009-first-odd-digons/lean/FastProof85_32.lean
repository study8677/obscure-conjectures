import FastTree85

namespace A359009.FastProof85_32
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices85 FastTree85
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(68,150),(70,153),(71,155),(72,156),(73,157),(74,158),(75,159),(76,160),(77,118),(78,118),(79,118),(80,118),(81,118),(82,118),(83,118),(84,118),(85,118)],[(69,151),(71,154),(72,156),(73,157),(74,158),(75,159),(76,160),(77,161),(78,119),(79,119),(80,119),(81,119),(82,119),(83,119),(84,119)],[(69,152),(71,154),(72,156),(73,157),(74,158),(75,159),(76,160),(77,161),(78,162),(79,120),(80,120),(81,120),(82,120),(83,120)],[(70,153),(72,155),(73,157),(74,158),(75,159),(76,160),(77,161),(78,162),(79,163),(80,121),(81,121),(82,121)],[(71,154),(73,156),(74,158),(75,159),(76,160),(77,161),(78,162),(79,163),(80,164),(81,122)],[(72,155),(73,157),(74,158),(75,159),(76,160),(77,161),(78,162),(79,163),(80,164)],[(73,156),(74,158),(75,159),(76,160),(77,161),(78,162),(79,163)],[(73,157),(74,158),(75,159),(76,160),(77,161),(78,162)],[(74,158),(75,159),(76,160),(77,161)],[(75,159),(76,160)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 85 data special 32 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<85,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 32≤a) (B : a≤32) (ab : a<b) (bc : b<c) (cn : c<85)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 85 a b) :
    special a b c=true∨CutOrSingle 85 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 85 data P (tree_support P M) data_size data_wf special rows 32 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof85_32
