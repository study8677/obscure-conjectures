import Vertices11

namespace A359009.Canon11_1
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay
open Vertices11
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def data : Array (Array (Array Nat)) := #[
  #[#[],#[],#[0,0,0,0,18,13,0,0],#[0,0,0,0,19,14,0],#[0,0,0,0,20,15],#[0,0,0,0,21],#[0,0,0,0],#[0,0,0],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[0,0,18,18,19,14,14],#[0,0,0,19,20,15],#[0,0,0,20,21],#[0,0,0,21],#[0,0,20],#[0,0],#[0],#[]],
  #[#[],#[],#[],#[],#[0,18,18,19,20,15],#[0,0,19,20,21],#[0,0,20,21],#[0,0,21],#[0,51],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[0,18,19,20,21],#[0,19,20,21],#[0,20,21],#[0,21],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[18,19,20,21],#[19,20,21],#[20,21],#[21],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[18,18,18],#[19,19],#[20],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[0,19],#[0],#[]],
  #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[]]]

theorem verified : verifyBlock s 11 1 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<11,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 1≤a) (U : a≤8) (ab : a<b) (bc : b<c) (cn : c<11) :
    CutOrSingle 11 P a b c := by
  have T : data.size=8 := rfl
  exact block_sound (by decide) 11 1 boxes P H data verified a b c L (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn

end A359009.Canon11_1
