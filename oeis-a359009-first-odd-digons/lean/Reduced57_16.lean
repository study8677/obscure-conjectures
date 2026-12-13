import Vertices57
import CanonicalRunReplay

namespace A359009.Reduced57_16
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices57
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(36,90),(40,93),(43,97),(45,100),(46,102),(47,74),(48,74),(49,74),(50,74),(51,74),(52,74),(53,74),(54,74),(55,74),(56,74),(57,74)],[(37,91),(41,94),(44,98),(45,101),(46,102),(47,103),(48,75),(49,75),(50,75),(51,75),(52,75),(53,75),(54,75),(55,75),(56,75)],[(38,92),(42,95),(45,99),(46,102),(47,103),(48,104),(49,76),(50,76),(51,76),(52,76),(53,76),(54,76),(55,76)],[(40,93),(44,97),(46,101),(47,103),(48,104),(49,105),(50,77),(51,77),(52,77),(53,77),(54,77)],[(41,94),(44,98),(46,101),(47,103),(48,104),(49,105),(50,106),(51,78),(52,78),(53,78)],[(42,95),(45,99),(47,102),(48,104),(49,105),(50,106),(51,107),(52,79)],[(43,96),(46,100),(48,103),(49,105),(50,106),(51,107)],[(43,97),(46,100),(48,103),(49,105),(50,106)],[(44,98),(46,101),(48,103),(49,105)],[(45,99),(47,102),(48,104)],[(45,100),(47,102)],[(46,101)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 57 16 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<57,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 16≤a) (U : a≤16) (ab : a<b) (bc : b<c) (cn : c<57)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 57 a b) :
    CutOrSingle 57 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 57 16 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced57_16
