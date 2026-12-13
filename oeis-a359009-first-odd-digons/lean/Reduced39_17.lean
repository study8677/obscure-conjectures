import Vertices39
import CanonicalRunReplay

namespace A359009.Reduced39_17
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices39
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(36,74),(37,75),(38,76),(39,57)],[(37,75),(38,76)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(38,76),(39,77)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 39 17 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<39,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 17≤a) (U : a≤18) (ab : a<b) (bc : b<c) (cn : c<39)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 39 a b) :
    CutOrSingle 39 P a b c := by
  have T : data.size=2 := rfl
  exact reduced_sound (by decide) 39 17 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced39_17
