import Vertices19

namespace A359009.Canon19_16
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay
open Vertices19
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def data : Array (Array (Array Nat)) := #[
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[]]]

theorem verified : verifyBlock s 19 16 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<19,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 16≤a) (U : a≤16) (ab : a<b) (bc : b<c) (cn : c<19) :
    CutOrSingle 19 P a b c := by
  have T : data.size=1 := rfl
  exact block_sound (by decide) 19 16 boxes P H data verified a b c L (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn

end A359009.Canon19_16
