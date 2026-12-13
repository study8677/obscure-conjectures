import FastTree91
import FastReducedSigned

namespace A359009.FastProof91_32
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices91 FastTree91
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(70,156),(73,161),(75,164),(76,166),(77,167),(78,168),(79,169),(80,124),(81,124),(82,124),(84,124),(86,124),(87,124),(88,124),(89,124),(90,124),(91,124)],[(71,157),(74,162),(76,165),(77,167),(78,168),(79,169),(80,170),(81,125),(82,125),(83,125),(84,125),(86,125),(87,125),(88,125),(89,125),(90,125)],[(71,158),(74,162),(76,165),(77,167),(78,168),(79,169),(80,170),(81,171),(82,126),(83,126),(84,126),(85,126),(86,126),(87,126),(88,126),(89,126)],[(72,159),(74,163),(76,165),(77,167),(78,168),(79,169),(80,170),(81,171),(82,172),(83,127),(84,127),(85,127),(86,127),(87,127),(88,127)],[(73,160),(75,164),(77,166),(78,168),(79,169),(80,170),(81,171),(82,172),(83,173),(84,128),(85,128),(86,128),(87,128)],[(73,161),(75,164),(77,166),(78,168),(79,169),(80,170),(81,171),(82,172),(83,173),(84,174),(85,129),(86,129)],[(74,162),(76,165),(78,167),(79,169),(80,170),(81,171),(82,172),(83,173),(84,174),(85,175)],[(75,163),(77,166),(78,168),(79,169),(80,170),(81,171),(82,172),(83,173),(84,174)],[(75,164),(77,166),(78,168),(79,169),(80,170),(81,171),(82,172),(83,173)],[(76,165),(78,167),(79,169),(80,170),(81,171),(82,172)],[(77,166),(79,168),(80,170),(81,171)],[(78,167),(79,169),(80,170)],[(79,168)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 91 data special 32 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<91,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 32≤a) (B : a≤32) (ab : a<b) (bc : b<c) (cn : c<91)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 91 a b) :
    special a b c=true∨CutOrSingle 91 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 91 data P (tree_support P M) data_size data_wf special rows 32 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof91_32
