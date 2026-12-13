import Vertices37
import CanonicalRunReplay

namespace A359009.Reduced37_13
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices37
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(29,64),(30,66),(31,67),(32,68),(33,69),(34,51),(35,51),(36,51),(37,51)],[(30,65),(31,67),(32,68),(33,69),(34,70),(35,52),(36,52)],[(30,66),(31,67),(32,68),(33,69),(34,70),(35,71)],[(31,67),(32,68),(33,69),(34,70)],[(32,68),(33,69)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(30,66),(31,67),(32,68),(33,69),(34,70),(35,52),(36,52),(37,52)],[(31,67),(32,68),(33,69),(34,70),(35,71),(36,53)],[(32,68),(33,69),(34,70),(35,71)],[(33,69),(34,70)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(32,68),(33,69),(34,70),(35,71),(36,53),(37,53)],[(33,69),(34,70),(35,71),(36,72)],[(34,70),(35,71)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(34,70),(35,71),(36,72),(37,54)],[(35,71),(36,72)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 37 13 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<37,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 13≤a) (U : a≤16) (ab : a<b) (bc : b<c) (cn : c<37)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 37 a b) :
    CutOrSingle 37 P a b c := by
  have T : data.size=4 := rfl
  exact reduced_sound (by decide) 37 13 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced37_13
