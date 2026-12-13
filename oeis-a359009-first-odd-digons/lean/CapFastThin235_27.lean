import CapRunFast

namespace A359009.CapFastThin235_27
open Lean.Grind Std A401089 ComplexPair OrderedRing
open A359009.RadicalPower FixedPairReplay CanonicalRowReplay CapRunFast Vertices235
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def D : Array (List (Nat×Int)) := #[
  [(83,1),(121,1),(139,1),(144,1),(146,1),(147,1),(148,1),(149,-1),(151,-1),(155,-1),(163,-1),(183,-1),(214,-1),(233,-1),(235,-1)],
  [(87,1),(127,1),(141,1),(146,1),(148,1),(149,1),(150,-1),(152,-1),(156,-1),(164,-1),(187,-1),(219,-1),(234,-1),(235,-1)],
  [(90,1),(132,1),(143,1),(147,1),(149,1),(150,1),(151,-1),(153,-1),(158,-1),(168,-1),(195,-1),(225,-1),(235,-1)]]
theorem verified : block 27 D=true := by decide +kernel
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (i j : Nat) (L : 27≤i) (U : i≤29) (G : i<j) (N : j<235)
    (e : (i,j)≠(0,2)) (f : (i,j)≠(18,140)) : residual (P i) (P j) p≠0 := by
  have Len : D.size=3 := rfl
  exact block_sound M p I O 27 D verified i j L
    (Nat.lt_of_le_of_lt U (by rw [Len]; decide)) G N e f

end A359009.CapFastThin235_27
