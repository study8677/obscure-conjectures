import FastTree89
import FastReducedSigned

namespace A359009.FastProof89_32
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices89 FastTree89
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(69,154),(72,158),(74,161),(75,163),(76,164),(77,165),(78,166),(79,122),(80,122),(81,122),(82,122),(84,122),(85,122),(86,122),(87,122),(88,122),(89,122)],[(70,155),(72,159),(74,161),(75,163),(76,164),(77,165),(78,166),(79,167),(80,123),(81,123),(82,123),(83,123),(84,123),(85,123),(86,123),(87,123),(88,123)],[(71,156),(73,160),(75,162),(76,164),(77,165),(78,166),(79,167),(80,168),(81,124),(82,124),(83,124),(84,124),(85,124),(86,124),(87,124)],[(71,157),(73,160),(75,162),(76,164),(77,165),(78,166),(79,167),(80,168),(81,169),(82,125),(83,125),(84,125),(85,125),(86,125)],[(72,158),(74,161),(76,163),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170),(83,126),(84,126),(85,126)],[(73,159),(75,162),(76,164),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170),(83,171),(84,127)],[(73,160),(75,162),(76,164),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170),(83,171)],[(74,161),(76,163),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170)],[(75,162),(77,164),(78,166),(79,167),(80,168),(81,169)],[(76,163),(77,165),(78,166),(79,167),(80,168)],[(77,164),(78,166),(79,167)],[(77,165),(78,166)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 89 data special 32 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<89,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 32≤a) (B : a≤32) (ab : a<b) (bc : b<c) (cn : c<89)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 89 a b) :
    special a b c=true∨CutOrSingle 89 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 89 data P (tree_support P M) data_size data_wf special rows 32 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof89_32
