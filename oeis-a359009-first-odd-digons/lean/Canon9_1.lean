import Vertices9

namespace A359009.Canon9_1
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay
open Vertices9
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def data : Array (Array (Array Nat)) := #[
  #[#[],#[],#[0,0,0,15,11,0],#[0,0,0,16,12],#[0,0,0,17],#[0,0,0],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[0,0,15,16,12],#[0,0,16,17],#[0,0,17],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[],#[0,15,16,17],#[0,16,17],#[0,17],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[15,16,17],#[16,17],#[17],#[]],
  #[#[],#[],#[],#[],#[],#[],#[15,15],#[16],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[0],#[]]]

theorem verified : verifyBlock s 9 1 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<9,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 1≤a) (U : a≤6) (ab : a<b) (bc : b<c) (cn : c<9) :
    CutOrSingle 9 P a b c := by
  have T : data.size=6 := rfl
  exact block_sound (by decide) 9 1 boxes P H data verified a b c L (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn

end A359009.Canon9_1
