import FastTree87
import FastReducedSigned

namespace A359009.FastProof87_31
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices87 FastTree87
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(68,150),(70,155),(72,157),(73,159),(74,160),(75,161),(76,162),(77,119),(78,119),(79,119),(80,119),(82,119),(83,119),(84,119),(85,119),(86,119),(87,119)],[(68,151),(70,155),(72,157),(73,159),(74,160),(75,161),(76,162),(77,163),(78,120),(79,120),(80,120),(81,120),(82,120),(83,120),(84,120),(85,120),(86,120)],[(69,152),(71,156),(73,158),(74,160),(75,161),(76,162),(77,163),(78,164),(79,121),(80,121),(81,121),(82,121),(83,121),(84,121),(85,121)],[(69,153),(71,156),(73,158),(74,160),(75,161),(76,162),(77,163),(78,164),(79,165),(80,122),(81,122),(82,122),(83,122),(84,122)],[(70,154),(72,157),(74,159),(75,161),(76,162),(77,163),(78,164),(79,165),(80,166),(81,123),(82,123),(83,123)],[(71,155),(73,158),(74,160),(75,161),(76,162),(77,163),(78,164),(79,165),(80,166),(81,167),(82,124)],[(72,156),(74,159),(75,161),(76,162),(77,163),(78,164),(79,165),(80,166),(81,167)],[(72,157),(74,159),(75,161),(76,162),(77,163),(78,164),(79,165),(80,166)],[(73,158),(75,160),(76,162),(77,163),(78,164),(79,165)],[(74,159),(75,161),(76,162),(77,163),(78,164)],[(75,160),(76,162),(77,163)],[(76,161)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 87 data special 31 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<87,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 31≤a) (B : a≤31) (ab : a<b) (bc : b<c) (cn : c<87)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 87 a b) :
    special a b c=true∨CutOrSingle 87 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 87 data P (tree_support P M) data_size data_wf special rows 31 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof87_31
