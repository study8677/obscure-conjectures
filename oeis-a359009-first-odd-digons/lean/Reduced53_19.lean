import Vertices53
import CanonicalRunReplay

namespace A359009.Reduced53_19
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices53
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(42,92),(43,95),(44,96),(45,97),(46,98),(47,99),(48,73),(49,73),(50,73),(51,73),(52,73),(53,73)],[(42,93),(44,95),(45,97),(46,98),(47,99),(48,100),(49,74),(50,74),(51,74),(52,74)],[(43,94),(44,96),(45,97),(46,98),(47,99),(48,100),(49,101),(50,75),(51,75)],[(44,95),(45,97),(46,98),(47,99),(48,100),(49,101),(50,102)],[(44,96),(45,97),(46,98),(47,99),(48,100),(49,101)],[(45,97),(46,98),(47,99),(48,100)],[(46,98),(47,99)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 53 19 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<53,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 19≤a) (U : a≤19) (ab : a<b) (bc : b<c) (cn : c<53)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 53 a b) :
    CutOrSingle 53 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 53 19 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced53_19
