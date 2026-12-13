import Vertices63
import CanonicalRunReplay

namespace A359009.Reduced63_17
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices63
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(38,98),(43,101),(46,106),(48,109),(49,111),(50,112),(51,81),(52,81),(54,81),(56,81),(57,81),(58,81),(59,81),(60,81),(61,81),(62,81),(63,81)],[(39,99),(44,102),(47,107),(49,110),(50,112),(51,113),(52,82),(53,82),(54,82),(56,82),(57,82),(58,82),(59,82),(60,82),(61,82),(62,82)],[(40,100),(45,103),(48,108),(50,111),(51,113),(52,114),(53,83),(54,83),(55,83),(56,83),(57,83),(58,83),(59,83),(60,83),(61,83)],[(41,101),(46,104),(49,109),(51,112),(52,114),(53,115),(54,84),(55,84),(56,84),(57,84),(58,84),(59,84),(60,84)],[(42,102),(46,105),(49,109),(51,112),(52,114),(53,115),(54,116),(55,85),(56,85),(57,85),(58,85),(59,85)],[(43,103),(47,106),(50,110),(52,113),(53,115),(54,116),(55,117),(56,86),(57,86),(58,86)],[(44,104),(48,107),(50,111),(52,113),(53,115),(54,116),(55,117),(56,118),(57,87)],[(45,105),(49,108),(51,112),(53,114),(54,116),(55,117),(56,118)],[(47,106),(50,110),(52,113),(53,115),(54,116),(55,117)],[(47,107),(50,110),(52,113),(53,115),(54,116)],[(48,108),(51,111),(53,114)],[(49,109),(51,112),(52,114)],[(50,110),(51,113)],[(50,111)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 63 17 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<63,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 17≤a) (U : a≤17) (ab : a<b) (bc : b<c) (cn : c<63)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 63 a b) :
    CutOrSingle 63 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 63 17 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced63_17
