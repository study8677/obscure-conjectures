import FastTree91
import FastReducedSigned

namespace A359009.FastProof91_34
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices91 FastTree91
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,160),(74,163),(76,165),(77,167),(78,168),(79,169),(80,170),(81,171),(82,126),(83,126),(84,126),(85,126),(86,126),(87,126),(88,126),(89,126),(90,126),(91,126)],[(73,161),(75,164),(77,166),(78,168),(79,169),(80,170),(81,171),(82,172),(83,127),(84,127),(85,127),(86,127),(87,127),(88,127),(89,127),(90,127)],[(74,162),(76,165),(77,167),(78,168),(79,169),(80,170),(81,171),(82,172),(83,173),(84,128),(85,128),(86,128),(87,128),(88,128),(89,128)],[(74,163),(76,165),(77,167),(78,168),(79,169),(80,170),(81,171),(82,172),(83,173),(84,174),(85,129),(86,129),(87,129),(88,129)],[(75,164),(77,166),(78,168),(79,169),(80,170),(81,171),(82,172),(83,173),(84,174),(85,175),(86,130),(87,130)],[(76,165),(78,167),(79,169),(80,170),(81,171),(82,172),(83,173),(84,174),(85,175),(86,176)],[(77,166),(78,168),(79,169),(80,170),(81,171),(82,172),(83,173),(84,174),(85,175)],[(78,167),(79,169),(80,170),(81,171),(82,172),(83,173),(84,174)],[(79,168),(80,170),(81,171),(82,172),(83,173)],[(79,169),(80,170),(81,171),(82,172)],[(80,170),(81,171)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 91 data special 34 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<91,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 34≤a) (B : a≤34) (ab : a<b) (bc : b<c) (cn : c<91)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 91 a b) :
    special a b c=true∨CutOrSingle 91 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 91 data P (tree_support P M) data_size data_wf special rows 34 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof91_34
