import Vertices23

namespace A359009.Canon23_19
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay
open Vertices23
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def data : Array (Array (Array Nat)) := #[
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[]]]

theorem verified : verifyBlock s 23 19 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<23,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 19≤a) (U : a≤20) (ab : a<b) (bc : b<c) (cn : c<23) :
    CutOrSingle 23 P a b c := by
  have T : data.size=2 := rfl
  exact block_sound (by decide) 23 19 boxes P H data verified a b c L (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn

end A359009.Canon23_19
