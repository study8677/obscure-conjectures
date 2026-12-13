import Vertices59
import CanonicalRunReplay

namespace A359009.Reduced59_19
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices59
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(43,98),(46,102),(48,105),(49,107),(50,108),(51,79),(52,79),(53,79),(54,79),(55,79),(56,79),(57,79),(58,79),(59,79)],[(44,99),(47,103),(48,106),(49,107),(50,108),(51,109),(52,80),(53,80),(54,80),(55,80),(56,80),(57,80),(58,80)],[(45,100),(47,104),(49,106),(50,108),(51,109),(52,110),(53,81),(54,81),(55,81),(56,81),(57,81)],[(46,101),(48,105),(49,107),(50,108),(51,109),(52,110),(53,111),(54,82),(55,82),(56,82)],[(46,102),(48,105),(49,107),(50,108),(51,109),(52,110),(53,111),(54,112),(55,83)],[(47,103),(49,106),(50,108),(51,109),(52,110),(53,111),(54,112)],[(48,104),(50,107),(51,109),(52,110),(53,111)],[(48,105),(50,107),(51,109),(52,110)],[(49,106),(50,108),(51,109)],[(50,107)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 59 19 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<59,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 19≤a) (U : a≤19) (ab : a<b) (bc : b<c) (cn : c<59)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 59 a b) :
    CutOrSingle 59 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 59 19 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced59_19
