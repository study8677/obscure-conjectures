import Vertices67
import CanonicalRunReplay

namespace A359009.Reduced67_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices67
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(52,116),(54,119),(55,121),(56,122),(57,123),(58,124),(59,125),(60,92),(61,92),(62,92),(63,92),(64,92),(65,92),(66,92),(67,92)],[(53,117),(55,120),(56,122),(57,123),(58,124),(59,125),(60,126),(61,93),(62,93),(63,93),(64,93),(65,93),(66,93)],[(54,118),(56,121),(57,123),(58,124),(59,125),(60,126),(61,127),(62,94),(63,94),(64,94),(65,94)],[(54,119),(56,121),(57,123),(58,124),(59,125),(60,126),(61,127),(62,128),(63,95),(64,95)],[(55,120),(57,122),(58,124),(59,125),(60,126),(61,127),(62,128),(63,129)],[(56,121),(57,123),(58,124),(59,125),(60,126),(61,127),(62,128)],[(57,122),(58,124),(59,125),(60,126),(61,127)],[(57,123),(58,124),(59,125),(60,126)],[(58,124),(59,125)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 67 24 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<67,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 24≤a) (U : a≤24) (ab : a<b) (bc : b<c) (cn : c<67)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 67 a b) :
    CutOrSingle 67 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 67 24 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced67_24
