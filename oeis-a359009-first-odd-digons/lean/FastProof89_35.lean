import FastTree89
import FastReducedSigned

namespace A359009.FastProof89_35
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices89 FastTree89
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(73,160),(75,162),(76,164),(77,165),(78,166),(79,167),(80,168),(81,169),(82,125),(83,125),(84,125),(85,125),(86,125),(87,125),(88,125),(89,125)],[(74,161),(75,163),(76,164),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170),(83,126),(84,126),(85,126),(86,126),(87,126),(88,126)],[(75,162),(76,164),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170),(83,171),(84,127),(85,127),(86,127),(87,127)],[(76,163),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170),(83,171),(84,172),(85,128),(86,128)],[(76,164),(77,165),(78,166),(79,167),(80,168),(81,169),(82,170),(83,171),(84,172),(85,173)],[(77,165),(78,166),(79,167),(80,168),(81,169),(82,170),(83,171),(84,172)],[(78,166),(79,167),(80,168),(81,169),(82,170),(83,171)],[(79,167),(80,168),(81,169),(82,170)],[(80,168),(81,169)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 89 data special 35 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<89,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 35≤a) (B : a≤35) (ab : a<b) (bc : b<c) (cn : c<89)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 89 a b) :
    special a b c=true∨CutOrSingle 89 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 89 data P (tree_support P M) data_size data_wf special rows 35 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof89_35
