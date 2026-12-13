import Vertices63
import CanonicalRunReplay

namespace A359009.Reduced63_27
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices63
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(56,118),(57,119),(58,120),(59,121),(60,122),(61,91),(62,91),(63,91)],[(57,119),(58,120),(59,121),(60,122),(61,123),(62,92)],[(58,120),(59,121),(60,122),(61,123)],[(59,121),(60,122)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 63 27 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<63,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 27≤a) (U : a≤27) (ab : a<b) (bc : b<c) (cn : c<63)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 63 a b) :
    CutOrSingle 63 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 63 27 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced63_27
