import Vertices69
import CanonicalRunReplay

namespace A359009.Reduced69_21
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices69
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(49,112),(53,118),(55,122),(56,124),(57,125),(58,91),(59,91),(60,91),(62,91),(64,91),(65,91),(66,91),(67,91),(68,91),(69,91)],[(49,113),(53,118),(55,122),(56,124),(57,125),(58,126),(59,92),(60,92),(61,92),(62,92),(64,92),(65,92),(66,92),(67,92),(68,92)],[(50,114),(54,119),(56,123),(57,125),(58,126),(59,127),(60,93),(61,93),(62,93),(63,93),(64,93),(65,93),(66,93),(67,93)],[(51,115),(54,120),(56,123),(57,125),(58,126),(59,127),(60,128),(61,94),(62,94),(63,94),(64,94),(65,94),(66,94)],[(52,116),(55,121),(57,124),(58,126),(59,127),(60,128),(61,129),(62,95),(63,95),(64,95),(65,95)],[(53,117),(56,122),(58,125),(59,127),(60,128),(61,129),(62,130),(63,96),(64,96)],[(53,118),(56,122),(58,125),(59,127),(60,128),(61,129),(62,130),(63,131)],[(54,119),(56,123),(58,125),(59,127),(60,128),(61,129),(62,130)],[(55,120),(57,124),(59,126),(60,128),(61,129)],[(55,121),(57,124),(59,126),(60,128)],[(56,122),(58,125),(59,127)],[(56,123),(58,125)],[(57,124)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 69 21 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<69,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 21≤a) (U : a≤21) (ab : a<b) (bc : b<c) (cn : c<69)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 69 a b) :
    CutOrSingle 69 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 69 21 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced69_21
