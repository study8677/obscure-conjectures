import Vertices5

namespace A359009.Canon5_1
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay
open Vertices5
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def data : Array (Array (Array Nat)) := #[
  #[#[],#[],#[0,9],#[0],#[]],
  #[#[],#[],#[],#[9],#[]]]

theorem verified : verifyBlock s 5 1 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<5,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 1≤a) (U : a≤2) (ab : a<b) (bc : b<c) (cn : c<5) :
    CutOrSingle 5 P a b c := by
  have T : data.size=2 := rfl
  exact block_sound (by decide) 5 1 boxes P H data verified a b c L (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn

end A359009.Canon5_1
