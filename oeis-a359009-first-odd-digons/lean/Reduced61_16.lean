import Vertices61
import CanonicalRunReplay

namespace A359009.Reduced61_16
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices61
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(35,94),(38,96),(43,99),(46,104),(47,107),(48,108),(49,78),(50,78),(52,78),(54,78),(55,78),(56,78),(57,78),(58,78),(59,78),(60,78),(61,78)],[(36,95),(39,97),(44,100),(46,105),(48,107),(49,109),(50,79),(51,79),(52,79),(54,79),(55,79),(56,79),(57,79),(58,79),(59,79),(60,79)],[(37,96),(41,98),(45,102),(47,106),(48,108),(49,109),(50,110),(51,80),(52,80),(53,80),(54,80),(55,80),(56,80),(57,80),(58,80),(59,80)],[(38,97),(42,99),(46,103),(48,107),(49,109),(50,110),(51,111),(52,81),(53,81),(54,81),(55,81),(56,81),(57,81),(58,81)],[(39,98),(43,100),(47,104),(49,108),(50,110),(51,111),(52,112),(53,82),(54,82),(55,82),(56,82),(57,82)],[(40,99),(44,101),(47,105),(49,108),(50,110),(51,111),(52,112),(53,113),(54,83),(55,83),(56,83)],[(41,100),(45,102),(48,106),(50,109),(51,111),(52,112),(53,113),(54,114),(55,84)],[(42,101),(46,103),(49,107),(51,110),(52,112),(53,113),(54,114)],[(43,102),(47,104),(49,108),(51,110),(52,112),(53,113)],[(44,103),(47,105),(49,108),(51,110),(52,112)],[(46,104),(49,107),(51,110)],[(47,105),(49,108),(50,110)],[(47,106),(49,108)],[(48,107)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 61 16 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<61,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 16≤a) (U : a≤16) (ab : a<b) (bc : b<c) (cn : c<61)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 61 a b) :
    CutOrSingle 61 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 61 16 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced61_16
