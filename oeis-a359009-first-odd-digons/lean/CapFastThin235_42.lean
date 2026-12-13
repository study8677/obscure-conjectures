import CapRunFast

namespace A359009.CapFastThin235_42
open Lean.Grind Std A401089 ComplexPair OrderedRing
open A359009.RadicalPower FixedPairReplay CanonicalRowReplay CapRunFast Vertices235
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def D : Array (List (Nat×Int)) := #[
  [(110,1),(150,1),(158,1),(161,1),(162,1),(163,-1),(166,-1),(180,-1),(209,-1),(229,-1),(235,-1)],
  [(111,1),(151,1),(159,1),(162,1),(163,1),(164,-1),(168,-1),(188,-1),(216,-1),(232,-1),(235,-1)],
  [(113,1),(152,1),(161,1),(163,1),(164,1),(165,-1),(169,-1),(189,-1),(216,-1),(232,-1),(235,-1)]]
theorem verified : block 42 D=true := by decide +kernel
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (i j : Nat) (L : 42≤i) (U : i≤44) (G : i<j) (N : j<235)
    (e : (i,j)≠(0,2)) (f : (i,j)≠(18,140)) : residual (P i) (P j) p≠0 := by
  have Len : D.size=3 := rfl
  exact block_sound M p I O 42 D verified i j L
    (Nat.lt_of_le_of_lt U (by rw [Len]; decide)) G N e f

end A359009.CapFastThin235_42
