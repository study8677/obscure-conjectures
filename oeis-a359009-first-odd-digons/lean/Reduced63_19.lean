import Vertices63
import CanonicalRunReplay

namespace A359009.Reduced63_19
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices63
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(44,102),(48,107),(50,111),(51,113),(52,114),(53,83),(54,83),(55,83),(56,83),(57,83),(58,83),(59,83),(60,83),(61,83),(62,83),(63,83)],[(45,103),(48,108),(50,111),(51,113),(52,114),(53,115),(54,84),(55,84),(56,84),(57,84),(58,84),(59,84),(60,84),(61,84),(62,84)],[(46,104),(49,109),(51,112),(52,114),(53,115),(54,116),(55,85),(56,85),(57,85),(58,85),(59,85),(60,85),(61,85)],[(47,105),(50,110),(52,113),(53,115),(54,116),(55,117),(56,86),(57,86),(58,86),(59,86),(60,86)],[(47,106),(50,110),(52,113),(53,115),(54,116),(55,117),(56,118),(57,87),(58,87),(59,87)],[(48,107),(51,111),(53,114),(54,116),(55,117),(56,118),(57,119),(58,88)],[(49,108),(51,112),(53,114),(54,116),(55,117),(56,118),(57,119)],[(50,109),(52,113),(53,115),(54,116),(55,117),(56,118)],[(50,110),(52,113),(53,115),(54,116),(55,117)],[(51,111),(53,114),(54,116)],[(51,112),(53,114)],[(52,113)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 63 19 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<63,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 19≤a) (U : a≤19) (ab : a<b) (bc : b<c) (cn : c<63)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 63 a b) :
    CutOrSingle 63 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 63 19 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced63_19
