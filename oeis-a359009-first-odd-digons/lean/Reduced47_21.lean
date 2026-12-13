import Vertices47
import CanonicalRunReplay

namespace A359009.Reduced47_21
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices47
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(44,90),(45,91),(46,92),(47,69)],[(45,91),(46,92)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(46,92),(47,93)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 47 21 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<47,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 21≤a) (U : a≤22) (ab : a<b) (bc : b<c) (cn : c<47)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 47 a b) :
    CutOrSingle 47 P a b c := by
  have T : data.size=2 := rfl
  exact reduced_sound (by decide) 47 21 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced47_21
