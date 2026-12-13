import Vertices59
import CanonicalRunReplay

namespace A359009.Reduced59_17
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices59
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(39,94),(43,98),(45,102),(46,104),(47,105),(48,106),(49,77),(50,77),(51,77),(52,77),(53,77),(54,77),(55,77),(56,77),(57,77),(58,77),(59,77)],[(40,95),(44,99),(46,103),(47,105),(48,106),(49,107),(50,78),(51,78),(52,78),(53,78),(54,78),(55,78),(56,78),(57,78),(58,78)],[(41,96),(45,100),(47,104),(48,106),(49,107),(50,108),(51,79),(52,79),(53,79),(54,79),(55,79),(56,79),(57,79)],[(42,97),(46,101),(48,105),(49,107),(50,108),(51,109),(52,80),(53,80),(54,80),(55,80),(56,80)],[(43,98),(46,102),(48,105),(49,107),(50,108),(51,109),(52,110),(53,81),(54,81),(55,81)],[(44,99),(47,103),(49,106),(50,108),(51,109),(52,110),(53,111),(54,82)],[(45,100),(47,104),(49,106),(50,108),(51,109),(52,110),(53,111)],[(46,101),(48,105),(50,107),(51,109),(52,110)],[(46,102),(48,105),(50,107),(51,109)],[(47,103),(49,106),(50,108)],[(47,104),(49,106)],[(48,105)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 59 17 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<59,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 17≤a) (U : a≤17) (ab : a<b) (bc : b<c) (cn : c<59)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 59 a b) :
    CutOrSingle 59 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 59 17 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced59_17
