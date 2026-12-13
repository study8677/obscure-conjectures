import Vertices59
import CanonicalRunReplay

namespace A359009.Reduced59_23
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices59
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(49,106),(50,108),(51,109),(52,110),(53,111),(54,112),(55,83),(56,83),(57,83),(58,83),(59,83)],[(49,107),(50,108),(51,109),(52,110),(53,111),(54,112),(55,113),(56,84),(57,84),(58,84)],[(50,108),(51,109),(52,110),(53,111),(54,112),(55,113),(56,114),(57,85)],[(51,109),(52,110),(53,111),(54,112),(55,113),(56,114)],[(52,110),(53,111),(54,112),(55,113)],[(53,111),(54,112)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 59 23 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<59,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 23≤a) (U : a≤23) (ab : a<b) (bc : b<c) (cn : c<59)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 59 a b) :
    CutOrSingle 59 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 59 23 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced59_23
