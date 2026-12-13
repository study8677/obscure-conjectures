import Vertices53
import CanonicalRunReplay

namespace A359009.Reduced53_16
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices53
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(37,86),(40,90),(42,93),(43,95),(44,96),(45,70),(46,70),(47,70),(48,70),(49,70),(50,70),(51,70),(52,70),(53,70)],[(38,87),(41,91),(43,94),(44,96),(45,97),(46,71),(47,71),(48,71),(49,71),(50,71),(51,71),(52,71)],[(39,88),(42,92),(43,95),(44,96),(45,97),(46,98),(47,72),(48,72),(49,72),(50,72),(51,72)],[(40,89),(42,93),(44,95),(45,97),(46,98),(47,99),(48,73),(49,73),(50,73)],[(41,90),(43,94),(44,96),(45,97),(46,98),(47,99),(48,100),(49,74)],[(41,91),(43,94),(44,96),(45,97),(46,98),(47,99),(48,100)],[(42,92),(44,95),(45,97),(46,98),(47,99)],[(43,93),(45,96),(46,98)],[(43,94),(45,96)],[(44,95)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 53 16 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<53,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 16≤a) (U : a≤16) (ab : a<b) (bc : b<c) (cn : c<53)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 53 a b) :
    CutOrSingle 53 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 53 16 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced53_16
