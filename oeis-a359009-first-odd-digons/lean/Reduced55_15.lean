import Vertices55
import CanonicalRunReplay

namespace A359009.Reduced55_15
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices55
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(34,86),(39,89),(41,94),(43,96),(44,98),(45,71),(46,71),(47,71),(48,71),(49,71),(50,71),(51,71),(52,71),(53,71),(54,71),(55,71)],[(35,87),(39,90),(42,94),(43,97),(44,98),(45,99),(46,72),(47,72),(48,72),(49,72),(50,72),(51,72),(52,72),(53,72),(54,72)],[(36,88),(40,91),(43,95),(44,98),(45,99),(46,100),(47,73),(48,73),(49,73),(50,73),(51,73),(52,73),(53,73)],[(37,89),(41,92),(43,96),(44,98),(45,99),(46,100),(47,101),(48,74),(49,74),(50,74),(51,74),(52,74)],[(38,90),(42,93),(44,97),(45,99),(46,100),(47,101),(48,102),(49,75),(50,75),(51,75)],[(39,91),(42,94),(44,97),(45,99),(46,100),(47,101),(48,102),(49,103),(50,76)],[(40,92),(43,95),(45,98),(46,100),(47,101),(48,102),(49,103)],[(41,93),(44,96),(46,99),(47,101),(48,102)],[(42,94),(44,97),(46,99),(47,101)],[(43,95),(45,98),(46,100)],[(43,96),(45,98)],[(44,97)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 55 15 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<55,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 15≤a) (U : a≤15) (ab : a<b) (bc : b<c) (cn : c<55)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 55 a b) :
    CutOrSingle 55 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 55 15 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced55_15
