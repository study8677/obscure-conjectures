import Vertices65
import CanonicalRunReplay

namespace A359009.Reduced65_19
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices65
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(44,104),(48,109),(50,113),(51,115),(52,116),(53,117),(54,85),(55,85),(56,85),(58,85),(59,85),(60,85),(61,85),(62,85),(63,85),(64,85),(65,85)],[(45,105),(49,110),(51,114),(52,116),(53,117),(54,118),(55,86),(56,86),(57,86),(58,86),(59,86),(60,86),(61,86),(62,86),(63,86),(64,86)],[(46,106),(50,111),(52,115),(53,117),(54,118),(55,119),(56,87),(57,87),(58,87),(59,87),(60,87),(61,87),(62,87),(63,87)],[(47,107),(51,112),(53,116),(54,118),(55,119),(56,120),(57,88),(58,88),(59,88),(60,88),(61,88),(62,88)],[(48,108),(51,113),(53,116),(54,118),(55,119),(56,120),(57,121),(58,89),(59,89),(60,89),(61,89)],[(48,109),(51,113),(53,116),(54,118),(55,119),(56,120),(57,121),(58,122),(59,90),(60,90)],[(49,110),(52,114),(54,117),(55,119),(56,120),(57,121),(58,122),(59,123)],[(50,111),(53,115),(55,118),(56,120),(57,121),(58,122)],[(51,112),(53,116),(55,118),(56,120),(57,121)],[(51,113),(53,116),(55,118),(56,120)],[(52,114),(54,117),(55,119)],[(53,115),(54,118)],[(53,116)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 65 19 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<65,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 19≤a) (U : a≤19) (ab : a<b) (bc : b<c) (cn : c<65)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 65 a b) :
    CutOrSingle 65 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 65 19 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced65_19
