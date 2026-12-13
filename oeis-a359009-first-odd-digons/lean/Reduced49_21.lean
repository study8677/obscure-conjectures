import Vertices49
import CanonicalRunReplay

namespace A359009.Reduced49_21
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices49
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(44,92),(45,93),(46,94),(47,95),(48,71),(49,71)],[(45,93),(46,94),(47,95),(48,96)],[(46,94),(47,95)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(46,94),(47,95),(48,96),(49,72)],[(47,95),(48,96)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(48,96),(49,97)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 49 21 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<49,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 21≤a) (U : a≤23) (ab : a<b) (bc : b<c) (cn : c<49)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 49 a b) :
    CutOrSingle 49 P a b c := by
  have T : data.size=3 := rfl
  exact reduced_sound (by decide) 49 21 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced49_21
