import Vertices33
import CanonicalRunReplay

namespace A359009.Reduced33_13
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices33
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(28,60),(29,61),(30,62),(31,63),(32,47),(33,47)],[(29,61),(30,62),(31,63),(32,64)],[(30,62),(31,63)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(30,62),(31,63),(32,64),(33,48)],[(31,63),(32,64)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(32,64),(33,65)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 33 13 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<33,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 13≤a) (U : a≤15) (ab : a<b) (bc : b<c) (cn : c<33)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 33 a b) :
    CutOrSingle 33 P a b c := by
  have T : data.size=3 := rfl
  exact reduced_sound (by decide) 33 13 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced33_13
