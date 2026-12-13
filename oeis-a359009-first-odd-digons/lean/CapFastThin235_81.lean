import CapRunFast

namespace A359009.CapFastThin235_81
open Lean.Grind Std A401089 ComplexPair OrderedRing
open A359009.RadicalPower FixedPairReplay CanonicalRowReplay CapRunFast Vertices235
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def D : Array (List (Nat×Int)) := #[
  [(192,1),(198,1),(200,1),(201,1),(202,-1),(204,-1),(208,-1),(215,-1),(223,-1),(230,-1),(234,-1),(235,-1)],
  [(193,1),(199,1),(201,1),(202,1),(203,1),(205,-1),(209,-1),(215,-1),(223,-1),(230,-1),(234,-1),(235,-1)],
  [(194,1),(200,1),(202,1),(203,1),(204,1),(206,-1),(210,-1),(216,-1),(224,-1),(231,-1),(234,-1),(235,1)]]
theorem verified : block 81 D=true := by decide +kernel
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (i j : Nat) (L : 81≤i) (U : i≤83) (G : i<j) (N : j<235)
    (e : (i,j)≠(0,2)) (f : (i,j)≠(18,140)) : residual (P i) (P j) p≠0 := by
  have Len : D.size=3 := rfl
  exact block_sound M p I O 81 D verified i j L
    (Nat.lt_of_le_of_lt U (by rw [Len]; decide)) G N e f

end A359009.CapFastThin235_81
