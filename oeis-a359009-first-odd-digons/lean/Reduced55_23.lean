import Vertices55
import CanonicalRunReplay

namespace A359009.Reduced55_23
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices55
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(48,102),(49,103),(50,104),(51,105),(52,106),(53,79),(54,79),(55,79)],[(49,103),(50,104),(51,105),(52,106),(53,107),(54,80)],[(50,104),(51,105),(52,106),(53,107)],[(51,105),(52,106)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 55 23 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<55,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 23≤a) (U : a≤23) (ab : a<b) (bc : b<c) (cn : c<55)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 55 a b) :
    CutOrSingle 55 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 55 23 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced55_23
