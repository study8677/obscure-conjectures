import Vertices69
import CanonicalRunReplay

namespace A359009.Reduced69_28
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices69
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(58,126),(59,127),(60,128),(61,129),(62,130),(63,131),(64,132),(65,98),(66,98),(67,98),(68,98),(69,98)],[(59,127),(60,128),(61,129),(62,130),(63,131),(64,132),(65,133),(66,99),(67,99),(68,99)],[(60,128),(61,129),(62,130),(63,131),(64,132),(65,133),(66,134),(67,100)],[(61,129),(62,130),(63,131),(64,132),(65,133),(66,134)],[(62,130),(63,131),(64,132),(65,133)],[(63,131),(64,132)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 69 28 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<69,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 28≤a) (U : a≤28) (ab : a<b) (bc : b<c) (cn : c<69)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 69 a b) :
    CutOrSingle 69 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 69 28 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced69_28
