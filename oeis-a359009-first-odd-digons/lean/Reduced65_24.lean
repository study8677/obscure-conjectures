import Vertices65
import CanonicalRunReplay

namespace A359009.Reduced65_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices65
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(52,114),(54,117),(55,119),(56,120),(57,121),(58,122),(59,90),(60,90),(61,90),(62,90),(63,90),(64,90),(65,90)],[(52,115),(54,117),(55,119),(56,120),(57,121),(58,122),(59,123),(60,91),(61,91),(62,91),(63,91),(64,91)],[(53,116),(54,118),(55,119),(56,120),(57,121),(58,122),(59,123),(60,124),(61,92),(62,92),(63,92)],[(54,117),(55,119),(56,120),(57,121),(58,122),(59,123),(60,124),(61,125),(62,93)],[(55,118),(56,120),(57,121),(58,122),(59,123),(60,124),(61,125)],[(55,119),(56,120),(57,121),(58,122),(59,123),(60,124)],[(56,120),(57,121),(58,122),(59,123)],[(57,121),(58,122)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 65 24 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<65,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 24≤a) (U : a≤24) (ab : a<b) (bc : b<c) (cn : c<65)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 65 a b) :
    CutOrSingle 65 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 65 24 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced65_24
