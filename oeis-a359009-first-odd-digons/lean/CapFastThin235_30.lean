import CapRunFast

namespace A359009.CapFastThin235_30
open Lean.Grind Std A401089 ComplexPair OrderedRing
open A359009.RadicalPower FixedPairReplay CanonicalRowReplay CapRunFast Vertices235
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def D : Array (List (Nat×Int)) := #[
  [(91,1),(134,1),(144,1),(148,1),(150,1),(151,1),(152,-1),(155,-1),(161,-1),(176,-1),(207,-1),(231,-1),(235,-1)],
  [(93,1),(138,1),(146,1),(149,1),(151,1),(152,1),(153,-1),(156,-1),(162,-1),(178,-1),(210,-1),(231,-1),(235,-1)],
  [(94,1),(140,1),(148,1),(151,1),(152,1),(153,1),(155,-1),(159,-1),(169,-1),(197,-1),(226,-1),(235,-1)]]
theorem verified : block 30 D=true := by decide +kernel
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (i j : Nat) (L : 30≤i) (U : i≤32) (G : i<j) (N : j<235)
    (e : (i,j)≠(0,2)) (f : (i,j)≠(18,140)) : residual (P i) (P j) p≠0 := by
  have Len : D.size=3 := rfl
  exact block_sound M p I O 30 D verified i j L
    (Nat.lt_of_le_of_lt U (by rw [Len]; decide)) G N e f

end A359009.CapFastThin235_30
