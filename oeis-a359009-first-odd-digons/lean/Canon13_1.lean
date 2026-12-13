import Vertices13

namespace A359009.Canon13_1
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay
open Vertices13
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def data : Array (Array (Array Nat)) := #[
  #[#[],#[],#[0,0,0,0,22,21,15,0,0,0],#[0,0,0,0,0,22,16,0,0],#[0,0,0,0,0,23,17,0],#[0,0,0,0,0,24,18],#[0,0,0,0,0,25],#[0,0,0,0,23],#[0,0,0,0],#[0,0,0],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[0,0,0,21,21,22,16,16,0],#[0,0,0,0,22,23,17,17],#[0,0,0,0,23,24,18],#[0,0,0,0,24,25],#[0,0,0,0,25],#[0,0,0,23],#[0,0,0],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[],#[0,0,21,21,22,23,17,17],#[0,0,0,22,23,24,18],#[0,0,0,23,24,25],#[0,0,0,24,25],#[0,0,0,25],#[0,0,24],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[0,21,21,22,23,24,18],#[0,0,22,23,24,25],#[0,0,23,24,25],#[0,0,24,25],#[0,0,25],#[0,24],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[21,21,22,23,24,25],#[0,22,23,24,25],#[0,23,24,25],#[0,24,25],#[0,25],#[88],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[21,22,23,24,25],#[22,23,24,25],#[23,24,25],#[24,25],#[25],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[21,21,21,21],#[22,22,22],#[23,23],#[24],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,22,22],#[0,23],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[]]]

theorem verified : verifyBlock s 13 1 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<13,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 1≤a) (U : a≤10) (ab : a<b) (bc : b<c) (cn : c<13) :
    CutOrSingle 13 P a b c := by
  have T : data.size=10 := rfl
  exact block_sound (by decide) 13 1 boxes P H data verified a b c L (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn

end A359009.Canon13_1
