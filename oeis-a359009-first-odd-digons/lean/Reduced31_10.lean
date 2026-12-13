import Vertices31
import CanonicalRunReplay

namespace A359009.Reduced31_10
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices31
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[(23,52),(25,54),(26,56),(27,57),(28,42),(29,42),(30,42),(31,42)],[(24,53),(25,55),(26,56),(27,57),(28,58),(29,43),(30,43)],[(25,54),(26,56),(27,57),(28,58),(29,59)],[(25,55),(26,56),(27,57),(28,58)],[(26,56),(27,57)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[(25,54),(26,56),(27,57),(28,58),(29,43),(30,43),(31,43)],[(25,55),(26,56),(27,57),(28,58),(29,59),(30,44)],[(26,56),(27,57),(28,58),(29,59)],[(27,57),(28,58)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[(26,56),(27,57),(28,58),(29,59),(30,44),(31,44)],[(27,57),(28,58),(29,59),(30,60)],[(28,58),(29,59)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 31 10 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<31,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 10≤a) (U : a≤12) (ab : a<b) (bc : b<c) (cn : c<31)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 31 a b) :
    CutOrSingle 31 P a b c := by
  have T : data.size=3 := rfl
  exact reduced_sound (by decide) 31 10 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced31_10
