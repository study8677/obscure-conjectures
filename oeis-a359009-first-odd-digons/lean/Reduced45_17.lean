import Vertices45
import CanonicalRunReplay

namespace A359009.Reduced45_17
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices45
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(37,80),(38,82),(39,83),(40,84),(41,85),(42,63),(43,63),(44,63),(45,63)],[(37,81),(38,82),(39,83),(40,84),(41,85),(42,86),(43,64),(44,64)],[(38,82),(39,83),(40,84),(41,85),(42,86),(43,87)],[(39,83),(40,84),(41,85),(42,86)],[(40,84),(41,85)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(38,82),(39,83),(40,84),(41,85),(42,86),(43,64),(44,64),(45,64)],[(39,83),(40,84),(41,85),(42,86),(43,87),(44,65)],[(40,84),(41,85),(42,86),(43,87)],[(41,85),(42,86)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(40,84),(41,85),(42,86),(43,87),(44,65),(45,65)],[(41,85),(42,86),(43,87),(44,88)],[(42,86),(43,87)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(42,86),(43,87),(44,88),(45,66)],[(43,87),(44,88)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 45 17 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<45,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 17≤a) (U : a≤20) (ab : a<b) (bc : b<c) (cn : c<45)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 45 a b) :
    CutOrSingle 45 P a b c := by
  have T : data.size=4 := rfl
  exact reduced_sound (by decide) 45 17 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced45_17
