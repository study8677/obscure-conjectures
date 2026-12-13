import Vertices61
import CanonicalRunReplay

namespace A359009.Reduced61_22
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices61
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(48,106),(50,109),(51,111),(52,112),(53,113),(54,114),(55,84),(56,84),(57,84),(58,84),(59,84),(60,84),(61,84)],[(49,107),(51,110),(52,112),(53,113),(54,114),(55,115),(56,85),(57,85),(58,85),(59,85),(60,85)],[(49,108),(51,110),(52,112),(53,113),(54,114),(55,115),(56,116),(57,86),(58,86),(59,86)],[(50,109),(51,111),(52,112),(53,113),(54,114),(55,115),(56,116),(57,117),(58,87)],[(51,110),(52,112),(53,113),(54,114),(55,115),(56,116),(57,117)],[(52,111),(53,113),(54,114),(55,115),(56,116)],[(52,112),(53,113),(54,114),(55,115)],[(53,113),(54,114)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 61 22 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<61,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 22≤a) (U : a≤22) (ab : a<b) (bc : b<c) (cn : c<61)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 61 a b) :
    CutOrSingle 61 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 61 22 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced61_22
