import CapRunFast

namespace A359009.CapFastThin235_39
open Lean.Grind Std A401089 ComplexPair OrderedRing
open A359009.RadicalPower FixedPairReplay CanonicalRowReplay CapRunFast Vertices235
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def D : Array (List (Nat×Int)) := #[
  [(105,1),(147,1),(155,1),(158,1),(159,1),(160,-1),(163,-1),(172,-1),(200,-1),(225,-1),(235,-1)],
  [(107,1),(148,1),(156,1),(159,1),(160,1),(161,-1),(164,-1),(175,-1),(204,-1),(227,-1),(235,-1)],
  [(108,1),(149,1),(157,1),(160,1),(161,1),(162,-1),(165,-1),(177,-1),(206,-1),(228,-1),(235,-1)]]
theorem verified : block 39 D=true := by decide +kernel
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (i j : Nat) (L : 39≤i) (U : i≤41) (G : i<j) (N : j<235)
    (e : (i,j)≠(0,2)) (f : (i,j)≠(18,140)) : residual (P i) (P j) p≠0 := by
  have Len : D.size=3 := rfl
  exact block_sound M p I O 39 D verified i j L
    (Nat.lt_of_le_of_lt U (by rw [Len]; decide)) G N e f

end A359009.CapFastThin235_39
