import FastTree89
import FastReducedSigned

namespace A359009.FastProof89_31
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices89 FastTree89
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(68,152),(71,157),(73,160),(74,162),(75,163),(76,164),(77,165),(78,121),(79,121),(80,121),(82,121),(84,121),(85,121),(86,121),(87,121),(88,121),(89,121)],[(69,153),(72,158),(74,161),(75,163),(76,164),(77,165),(78,166),(79,122),(80,122),(81,122),(82,122),(84,122),(85,122),(86,122),(87,122),(88,122)],[(70,154),(72,159),(74,161),(75,163),(76,164),(77,165),(78,166),(79,167),(80,123),(81,123),(82,123),(83,123),(84,123),(85,123),(86,123),(87,123)],[(70,155),(72,159),(74,161),(75,163),(76,164),(77,165),(78,166),(79,167),(80,168),(81,124),(82,124),(83,124),(84,124),(85,124),(86,124)],[(71,156),(73,160),(75,162),(76,164),(77,165),(78,166),(79,167),(80,168),(81,169),(82,125),(83,125),(84,125),(85,125)],[(71,157),(73,160),(75,162),(76,164),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170),(83,126),(84,126)],[(72,158),(74,161),(76,163),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170),(83,171)],[(73,159),(75,162),(76,164),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170)],[(73,160),(75,162),(77,164),(78,166),(79,167),(80,168),(81,169)],[(74,161),(76,163),(77,165),(78,166),(79,167),(80,168)],[(75,162),(77,164),(78,166),(79,167)],[(76,163),(77,165),(78,166)],[(77,164)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 89 data special 31 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<89,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 31≤a) (B : a≤31) (ab : a<b) (bc : b<c) (cn : c<89)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 89 a b) :
    special a b c=true∨CutOrSingle 89 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 89 data P (tree_support P M) data_size data_wf special rows 31 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof89_31
