import Vertices63
import CanonicalRunReplay

namespace A359009.Reduced63_22
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices63
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(49,108),(51,112),(52,114),(53,115),(54,116),(55,117),(56,86),(57,86),(58,86),(59,86),(60,86),(61,86),(62,86),(63,86)],[(49,109),(51,112),(52,114),(53,115),(54,116),(55,117),(56,118),(57,87),(58,87),(59,87),(60,87),(61,87),(62,87)],[(50,110),(52,113),(53,115),(54,116),(55,117),(56,118),(57,119),(58,88),(59,88),(60,88),(61,88)],[(51,111),(53,114),(54,116),(55,117),(56,118),(57,119),(58,120),(59,89),(60,89)],[(51,112),(53,114),(54,116),(55,117),(56,118),(57,119),(58,120),(59,121)],[(52,113),(53,115),(54,116),(55,117),(56,118),(57,119),(58,120)],[(53,114),(54,116),(55,117),(56,118),(57,119)],[(54,115),(55,117),(56,118)],[(54,116),(55,117)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 63 22 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<63,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 22≤a) (U : a≤22) (ab : a<b) (bc : b<c) (cn : c<63)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 63 a b) :
    CutOrSingle 63 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 63 22 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced63_22
