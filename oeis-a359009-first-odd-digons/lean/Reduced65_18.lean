import Vertices65
import CanonicalRunReplay

namespace A359009.Reduced65_18
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices65
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(40,102),(45,105),(48,110),(50,113),(51,115),(52,116),(53,84),(54,84),(56,84),(58,84),(59,84),(60,84),(61,84),(62,84),(63,84),(64,84),(65,84)],[(41,103),(46,106),(49,111),(51,114),(52,116),(53,117),(54,85),(55,85),(56,85),(58,85),(60,85),(61,85),(62,85),(63,85),(64,85)],[(42,104),(47,107),(50,112),(52,115),(53,117),(54,118),(55,86),(56,86),(57,86),(58,86),(60,86),(61,86),(62,86),(63,86)],[(44,105),(48,109),(51,113),(53,116),(54,118),(55,119),(56,87),(57,87),(58,87),(59,87),(60,87),(61,87),(62,87)],[(45,106),(49,110),(52,114),(53,117),(54,118),(55,119),(56,120),(57,88),(58,88),(59,88),(60,88),(61,88)],[(46,107),(50,111),(52,115),(54,117),(55,119),(56,120),(57,121),(58,89),(59,89),(60,89)],[(47,108),(51,112),(53,116),(54,118),(55,119),(56,120),(57,121),(58,122),(59,90)],[(48,109),(51,113),(53,116),(54,118),(55,119),(56,120),(57,121),(58,122)],[(49,110),(52,114),(54,117),(55,119),(56,120),(57,121)],[(50,111),(53,115),(55,118),(56,120)],[(50,112),(53,115),(55,118)],[(51,113),(53,116),(54,118)],[(52,114),(53,117)],[(52,115)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 65 18 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<65,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 18≤a) (U : a≤18) (ab : a<b) (bc : b<c) (cn : c<65)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 65 a b) :
    CutOrSingle 65 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 65 18 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced65_18
