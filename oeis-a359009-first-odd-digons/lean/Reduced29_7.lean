import Vertices29
import CanonicalRunReplay

namespace A359009.Reduced29_7
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices29
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[(16,45),(17,45),(19,46),(21,48),(22,50),(23,51),(24,37),(25,37),(26,37),(27,37),(28,37),(29,37)],[(17,46),(18,46),(20,47),(22,49),(23,51),(24,52),(25,38),(26,38),(27,38),(28,38)],[(18,47),(19,47),(21,48),(23,50),(24,52),(25,53),(26,39),(27,39)],[(19,49),(20,48),(22,49),(23,51),(24,52),(25,53),(26,54)],[(20,0),(21,49),(23,50),(24,52),(25,53)],[(21,0),(22,50),(23,51),(24,52)],[(22,0),(23,51)],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[(19,46),(21,48),(23,50),(24,52),(25,38),(26,38),(27,38),(28,38),(29,38)],[(20,47),(22,49),(23,51),(24,52),(25,53),(26,39),(27,39),(28,39)],[(21,48),(23,50),(24,52),(25,53),(26,54),(27,40)],[(22,49),(24,51),(25,53),(26,54)],[(23,50),(24,52),(25,53)],[(23,51),(24,52)],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[(21,48),(23,50),(24,52),(25,53),(26,39),(27,39),(28,39),(29,39)],[(22,49),(23,51),(24,52),(25,53),(26,54),(27,40),(28,40)],[(23,50),(24,52),(25,53),(26,54),(27,55)],[(24,51),(25,53),(26,54)],[(24,52),(25,53)],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 29 7 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<29,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 7≤a) (U : a≤9) (ab : a<b) (bc : b<c) (cn : c<29)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 29 a b) :
    CutOrSingle 29 P a b c := by
  have T : data.size=3 := rfl
  exact reduced_sound (by decide) 29 7 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced29_7
