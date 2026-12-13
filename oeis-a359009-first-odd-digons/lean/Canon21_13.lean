import Vertices21

namespace A359009.Canon21_13
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay
open Vertices21
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def data : Array (Array (Array Nat)) := #[
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,309,35,35,35,35],#[0,0,36,36,36],#[0,0,37,37],#[0,0,38],#[0,40],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,332,36,36],#[0,0,0,37],#[0,0,39],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0],#[0,0,0],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[]]]

theorem verified : verifyBlock s 21 13 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<21,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 13≤a) (U : a≤18) (ab : a<b) (bc : b<c) (cn : c<21) :
    CutOrSingle 21 P a b c := by
  have T : data.size=6 := rfl
  exact block_sound (by decide) 21 13 boxes P H data verified a b c L (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn

end A359009.Canon21_13
