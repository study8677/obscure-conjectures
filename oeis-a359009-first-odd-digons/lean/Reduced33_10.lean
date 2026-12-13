import Vertices33
import CanonicalRunReplay

namespace A359009.Reduced33_10
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices33
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[(24,54),(26,57),(27,59),(28,60),(29,44),(30,44),(31,44),(32,44),(33,44)],[(25,55),(27,58),(28,60),(29,61),(30,45),(31,45),(32,45)],[(25,56),(27,58),(28,60),(29,61),(30,62),(31,46)],[(26,57),(27,59),(28,60),(29,61),(30,62)],[(27,58),(28,60),(29,61)],[(27,59),(28,60)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[(25,56),(27,58),(28,60),(29,61),(30,45),(31,45),(32,45),(33,45)],[(26,57),(27,59),(28,60),(29,61),(30,62),(31,46),(32,46)],[(27,58),(28,60),(29,61),(30,62),(31,63)],[(27,59),(28,60),(29,61),(30,62)],[(28,60),(29,61)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[(27,58),(28,60),(29,61),(30,62),(31,46),(32,46),(33,46)],[(27,59),(28,60),(29,61),(30,62),(31,63),(32,47)],[(28,60),(29,61),(30,62),(31,63)],[(29,61),(30,62)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 33 10 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<33,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 10≤a) (U : a≤12) (ab : a<b) (bc : b<c) (cn : c<33)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 33 a b) :
    CutOrSingle 33 P a b c := by
  have T : data.size=3 := rfl
  exact reduced_sound (by decide) 33 10 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced33_10
