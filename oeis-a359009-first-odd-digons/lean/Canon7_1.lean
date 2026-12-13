import Vertices7

namespace A359009.Canon7_1
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay
open Vertices7
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def data : Array (Array (Array Nat)) := #[
  #[#[],#[],#[0,0,12,9],#[0,0,13],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[0,12,13],#[0,13],#[0],#[]],
  #[#[],#[],#[],#[],#[12,13],#[13],#[]],
  #[#[],#[],#[],#[],#[],#[12],#[]]]

theorem verified : verifyBlock s 7 1 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<7,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 1≤a) (U : a≤4) (ab : a<b) (bc : b<c) (cn : c<7) :
    CutOrSingle 7 P a b c := by
  have T : data.size=4 := rfl
  exact block_sound (by decide) 7 1 boxes P H data verified a b c L (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn

end A359009.Canon7_1
