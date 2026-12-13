import Vertices59
import CanonicalRunReplay

namespace A359009.Reduced59_16
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices59
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(36,92),(41,95),(44,100),(46,103),(47,105),(48,76),(49,76),(51,76),(53,76),(54,76),(55,76),(56,76),(57,76),(58,76),(59,76)],[(37,93),(42,96),(45,101),(46,104),(47,105),(48,106),(49,77),(50,77),(51,77),(52,77),(53,77),(54,77),(55,77),(56,77),(57,77),(58,77)],[(38,94),(42,97),(45,101),(47,104),(48,106),(49,107),(50,78),(51,78),(52,78),(53,78),(54,78),(55,78),(56,78),(57,78)],[(39,95),(43,98),(46,102),(48,105),(49,107),(50,108),(51,79),(52,79),(53,79),(54,79),(55,79),(56,79)],[(40,96),(44,99),(47,103),(48,106),(49,107),(50,108),(51,109),(52,80),(53,80),(54,80),(55,80)],[(41,97),(45,100),(47,104),(49,106),(50,108),(51,109),(52,110),(53,81),(54,81)],[(42,98),(46,101),(48,105),(49,107),(50,108),(51,109),(52,110),(53,111)],[(43,99),(46,102),(48,105),(49,107),(50,108),(51,109),(52,110)],[(44,100),(47,103),(49,106),(50,108),(51,109)],[(45,101),(47,104),(49,106),(50,108)],[(46,102),(48,105),(49,107)],[(47,103),(48,106)],[(47,104)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 59 16 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<59,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 16≤a) (U : a≤16) (ab : a<b) (bc : b<c) (cn : c<59)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 59 a b) :
    CutOrSingle 59 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 59 16 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced59_16
