import FastTree87
import FastReducedSigned

namespace A359009.FastProof87_36
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices87 FastTree87
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(74,160),(75,161),(76,162),(77,163),(78,164),(79,165),(80,166),(81,167),(82,124),(83,124),(84,124),(85,124),(86,124),(87,124)],[(75,161),(76,162),(77,163),(78,164),(79,165),(80,166),(81,167),(82,168),(83,125),(84,125),(85,125),(86,125)],[(76,162),(77,163),(78,164),(79,165),(80,166),(81,167),(82,168),(83,169),(84,126),(85,126)],[(77,163),(78,164),(79,165),(80,166),(81,167),(82,168),(83,169),(84,170)],[(78,164),(79,165),(80,166),(81,167),(82,168),(83,169)],[(79,165),(80,166),(81,167),(82,168)],[(80,166),(81,167)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 87 data special 36 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<87,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 36≤a) (B : a≤36) (ab : a<b) (bc : b<c) (cn : c<87)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 87 a b) :
    special a b c=true∨CutOrSingle 87 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 87 data P (tree_support P M) data_size data_wf special rows 36 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof87_36
