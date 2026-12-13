import Vertices29
import CanonicalRunReplay

namespace A359009.Reduced29_10
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices29
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[(23,50),(24,52),(25,53),(26,54),(27,40),(28,40),(29,40)],[(24,51),(25,53),(26,54),(27,55),(28,41)],[(24,52),(25,53),(26,54),(27,55)],[(25,53),(26,54)],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[(24,52),(25,53),(26,54),(27,55),(28,41),(29,41)],[(25,53),(26,54),(27,55),(28,56)],[(26,54),(27,55)],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[(26,54),(27,55),(28,56),(29,42)],[(27,55),(28,56)],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 29 10 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<29,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 10≤a) (U : a≤12) (ab : a<b) (bc : b<c) (cn : c<29)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 29 a b) :
    CutOrSingle 29 P a b c := by
  have T : data.size=3 := rfl
  exact reduced_sound (by decide) 29 10 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced29_10
