import Vertices35
import CanonicalRunReplay

namespace A359009.Reduced35_13
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices35
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(28,62),(29,63),(30,64),(31,65),(32,66),(33,49),(34,49),(35,49)],[(29,63),(30,64),(31,65),(32,66),(33,67),(34,50)],[(30,64),(31,65),(32,66),(33,67)],[(31,65),(32,66)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(30,64),(31,65),(32,66),(33,67),(34,50),(35,50)],[(31,65),(32,66),(33,67),(34,68)],[(32,66),(33,67)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(32,66),(33,67),(34,68),(35,51)],[(33,67),(34,68)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(34,68),(35,69)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 35 13 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<35,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 13≤a) (U : a≤16) (ab : a<b) (bc : b<c) (cn : c<35)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 35 a b) :
    CutOrSingle 35 P a b c := by
  have T : data.size=4 := rfl
  exact reduced_sound (by decide) 35 13 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced35_13
