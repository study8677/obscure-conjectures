import CapRunFast

namespace A359009.CapFastThin235_99
open Lean.Grind Std A401089 ComplexPair OrderedRing
open A359009.RadicalPower FixedPairReplay CanonicalRowReplay CapRunFast Vertices235
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def D : Array (List (Nat×Int)) := #[
  [(206,1),(214,1),(218,1),(220,1),(221,1),(222,1),(223,-1),(224,-1),(225,-1),(226,-1),(228,-1),(229,-1),(230,-1),(231,-1),(232,-1),(234,1),(235,1)],
  [(206,1),(215,1),(219,1),(221,1),(222,1),(223,1),(224,1),(225,-1),(226,-1),(227,-1),(228,-1),(229,-1),(230,-1),(231,-1),(232,1),(235,1)],
  [(207,1),(216,1),(220,1),(222,1),(223,1),(224,1),(225,1),(226,1),(227,-1),(228,-1),(229,-1),(230,-1),(231,1),(233,1),(235,1)]]
theorem verified : block 99 D=true := by decide +kernel
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (i j : Nat) (L : 99≤i) (U : i≤101) (G : i<j) (N : j<235)
    (e : (i,j)≠(0,2)) (f : (i,j)≠(18,140)) : residual (P i) (P j) p≠0 := by
  have Len : D.size=3 := rfl
  exact block_sound M p I O 99 D verified i j L
    (Nat.lt_of_le_of_lt U (by rw [Len]; decide)) G N e f

end A359009.CapFastThin235_99
