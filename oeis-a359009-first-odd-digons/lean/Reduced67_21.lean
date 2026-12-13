import Vertices67
import CanonicalRunReplay

namespace A359009.Reduced67_21
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices67
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(48,110),(51,115),(53,118),(54,120),(55,121),(56,122),(57,89),(58,89),(59,89),(60,89),(61,89),(62,89),(63,89),(64,89),(65,89),(66,89),(67,89)],[(49,111),(52,116),(54,119),(55,121),(56,122),(57,123),(58,90),(59,90),(60,90),(61,90),(62,90),(63,90),(64,90),(65,90),(66,90)],[(50,112),(53,117),(55,120),(56,122),(57,123),(58,124),(59,91),(60,91),(61,91),(62,91),(63,91),(64,91),(65,91)],[(51,113),(54,118),(55,121),(56,122),(57,123),(58,124),(59,125),(60,92),(61,92),(62,92),(63,92),(64,92)],[(51,114),(54,118),(56,121),(57,123),(58,124),(59,125),(60,126),(61,93),(62,93),(63,93)],[(52,115),(54,119),(56,121),(57,123),(58,124),(59,125),(60,126),(61,127),(62,94)],[(53,116),(55,120),(57,122),(58,124),(59,125),(60,126),(61,127)],[(53,117),(55,120),(57,122),(58,124),(59,125),(60,126)],[(54,118),(56,121),(57,123),(58,124),(59,125)],[(55,119),(57,122),(58,124)],[(55,120),(57,122)],[(56,121)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 67 21 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<67,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 21≤a) (U : a≤21) (ab : a<b) (bc : b<c) (cn : c<67)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 67 a b) :
    CutOrSingle 67 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 67 21 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced67_21
