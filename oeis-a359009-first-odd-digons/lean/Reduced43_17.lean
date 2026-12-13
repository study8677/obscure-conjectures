import Vertices43
import CanonicalRunReplay

namespace A359009.Reduced43_17
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices43
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(36,78),(37,79),(38,80),(39,81),(40,82),(41,61),(42,61),(43,61)],[(37,79),(38,80),(39,81),(40,82),(41,83),(42,62)],[(38,80),(39,81),(40,82),(41,83)],[(39,81),(40,82)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(38,80),(39,81),(40,82),(41,83),(42,62),(43,62)],[(39,81),(40,82),(41,83),(42,84)],[(40,82),(41,83)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(40,82),(41,83),(42,84),(43,63)],[(41,83),(42,84)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(42,84),(43,85)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 43 17 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<43,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 17≤a) (U : a≤20) (ab : a<b) (bc : b<c) (cn : c<43)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 43 a b) :
    CutOrSingle 43 P a b c := by
  have T : data.size=4 := rfl
  exact reduced_sound (by decide) 43 17 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced43_17
