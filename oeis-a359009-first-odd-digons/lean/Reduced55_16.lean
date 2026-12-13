import Vertices55
import CanonicalRunReplay

namespace A359009.Reduced55_16
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices55
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(37,88),(41,92),(43,96),(44,98),(45,99),(46,72),(47,72),(48,72),(49,72),(50,72),(51,72),(52,72),(53,72),(54,72),(55,72)],[(38,89),(41,93),(43,96),(44,98),(45,99),(46,100),(47,73),(48,73),(49,73),(50,73),(51,73),(52,73),(53,73),(54,73)],[(39,90),(42,94),(44,97),(45,99),(46,100),(47,101),(48,74),(49,74),(50,74),(51,74),(52,74),(53,74)],[(40,91),(43,95),(45,98),(46,100),(47,101),(48,102),(49,75),(50,75),(51,75),(52,75)],[(41,92),(44,96),(45,99),(46,100),(47,101),(48,102),(49,103),(50,76),(51,76)],[(42,93),(44,97),(46,99),(47,101),(48,102),(49,103),(50,104)],[(42,94),(44,97),(46,99),(47,101),(48,102),(49,103)],[(43,95),(45,98),(46,100),(47,101),(48,102)],[(44,96),(46,99),(47,101)],[(44,97),(46,99)],[(45,98)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 55 16 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<55,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 16≤a) (U : a≤16) (ab : a<b) (bc : b<c) (cn : c<55)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 55 a b) :
    CutOrSingle 55 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 55 16 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced55_16
