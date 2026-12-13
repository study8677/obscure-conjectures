import Vertices57
import CanonicalRunReplay

namespace A359009.Reduced57_21
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices57
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(45,100),(47,102),(48,104),(49,105),(50,106),(51,107),(52,79),(53,79),(54,79),(55,79),(56,79),(57,79)],[(46,101),(47,103),(48,104),(49,105),(50,106),(51,107),(52,108),(53,80),(54,80),(55,80),(56,80)],[(47,102),(48,104),(49,105),(50,106),(51,107),(52,108),(53,109),(54,81),(55,81)],[(48,103),(49,105),(50,106),(51,107),(52,108),(53,109),(54,110)],[(48,104),(49,105),(50,106),(51,107),(52,108),(53,109)],[(49,105),(50,106),(51,107),(52,108)],[(50,106),(51,107)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 57 21 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<57,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 21≤a) (U : a≤21) (ab : a<b) (bc : b<c) (cn : c<57)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 57 a b) :
    CutOrSingle 57 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 57 21 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced57_21
