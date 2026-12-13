import Vertices57
import CanonicalRunReplay

namespace A359009.Reduced57_22
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices57
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(47,102),(48,104),(49,105),(50,106),(51,107),(52,108),(53,80),(54,80),(55,80),(56,80),(57,80)],[(47,103),(48,104),(49,105),(50,106),(51,107),(52,108),(53,109),(54,81),(55,81),(56,81)],[(48,104),(49,105),(50,106),(51,107),(52,108),(53,109),(54,110),(55,82)],[(49,105),(50,106),(51,107),(52,108),(53,109),(54,110)],[(50,106),(51,107),(52,108),(53,109)],[(51,107),(52,108)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 57 22 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<57,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 22≤a) (U : a≤22) (ab : a<b) (bc : b<c) (cn : c<57)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 57 a b) :
    CutOrSingle 57 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 57 22 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced57_22
