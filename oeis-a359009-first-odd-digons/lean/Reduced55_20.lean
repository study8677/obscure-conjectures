import Vertices55
import CanonicalRunReplay

namespace A359009.Reduced55_20
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices55
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(44,96),(45,99),(46,100),(47,101),(48,102),(49,103),(50,76),(51,76),(52,76),(53,76),(54,76),(55,76)],[(44,97),(46,99),(47,101),(48,102),(49,103),(50,104),(51,77),(52,77),(53,77),(54,77)],[(45,98),(46,100),(47,101),(48,102),(49,103),(50,104),(51,105),(52,78),(53,78)],[(46,99),(47,101),(48,102),(49,103),(50,104),(51,105),(52,106)],[(46,100),(47,101),(48,102),(49,103),(50,104),(51,105)],[(47,101),(48,102),(49,103),(50,104)],[(48,102),(49,103)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 55 20 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<55,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 20≤a) (U : a≤20) (ab : a<b) (bc : b<c) (cn : c<55)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 55 a b) :
    CutOrSingle 55 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 55 20 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced55_20
