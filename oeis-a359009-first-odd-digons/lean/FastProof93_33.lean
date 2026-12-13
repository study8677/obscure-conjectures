import FastTree93
import FastReducedSigned

namespace A359009.FastProof93_33
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices93 FastTree93
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,160),(75,165),(77,168),(78,170),(79,171),(80,172),(81,173),(82,127),(83,127),(84,127),(86,127),(88,127),(89,127),(90,127),(91,127),(92,127),(93,127)],[(73,161),(75,166),(77,168),(78,170),(79,171),(80,172),(81,173),(82,174),(83,128),(84,128),(85,128),(86,128),(88,128),(89,128),(90,128),(91,128),(92,128)],[(73,162),(76,166),(78,169),(79,171),(80,172),(81,173),(82,174),(83,175),(84,129),(85,129),(86,129),(87,129),(88,129),(89,129),(90,129),(91,129)],[(74,163),(76,167),(78,169),(79,171),(80,172),(81,173),(82,174),(83,175),(84,176),(85,130),(86,130),(87,130),(88,130),(89,130),(90,130)],[(74,164),(76,167),(78,169),(79,171),(80,172),(81,173),(82,174),(83,175),(84,176),(85,177),(86,131),(87,131),(88,131),(89,131)],[(75,165),(77,168),(79,170),(80,172),(81,173),(82,174),(83,175),(84,176),(85,177),(86,178),(87,132),(88,132)],[(76,166),(78,169),(80,171),(81,173),(82,174),(83,175),(84,176),(85,177),(86,178),(87,179)],[(77,167),(79,170),(80,172),(81,173),(82,174),(83,175),(84,176),(85,177),(86,178)],[(77,168),(79,170),(80,172),(81,173),(82,174),(83,175),(84,176),(85,177)],[(78,169),(80,171),(81,173),(82,174),(83,175),(84,176)],[(79,170),(81,172),(82,174),(83,175)],[(80,171),(81,173),(82,174)],[(81,172)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedSigned.checkBlocks s 93 data special 33 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<93,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 33≤a) (B : a≤33) (ab : a<b) (bc : b<c) (cn : c<93)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 93 a b) :
    special a b c=true∨CutOrSingle 93 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 93 data P (tree_support P M) data_size data_wf special rows 33 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof93_33
