import Vertices69
import CanonicalRunReplay

namespace A359009.Reduced69_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices69
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(53,118),(55,122),(57,124),(58,126),(59,127),(60,128),(61,94),(62,94),(63,94),(64,94),(65,94),(66,94),(67,94),(68,94),(69,94)],[(54,119),(56,123),(57,125),(58,126),(59,127),(60,128),(61,129),(62,95),(63,95),(64,95),(65,95),(66,95),(67,95),(68,95)],[(54,120),(56,123),(58,125),(59,127),(60,128),(61,129),(62,130),(63,96),(64,96),(65,96),(66,96),(67,96)],[(55,121),(57,124),(58,126),(59,127),(60,128),(61,129),(62,130),(63,131),(64,97),(65,97),(66,97)],[(56,122),(58,125),(59,127),(60,128),(61,129),(62,130),(63,131),(64,132),(65,98)],[(56,123),(58,125),(59,127),(60,128),(61,129),(62,130),(63,131),(64,132)],[(57,124),(59,126),(60,128),(61,129),(62,130),(63,131)],[(58,125),(59,127),(60,128),(61,129),(62,130)],[(59,126),(60,128),(61,129)],[(59,127),(60,128)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 69 24 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<69,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 24≤a) (U : a≤24) (ab : a<b) (bc : b<c) (cn : c<69)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 69 a b) :
    CutOrSingle 69 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 69 24 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced69_24
