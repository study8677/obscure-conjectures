import CapRunFast

namespace A359009.CapFastThin235_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open A359009.RadicalPower FixedPairReplay CanonicalRowReplay CapRunFast Vertices235
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def D : Array (List (Nat×Int)) := #[
  [(74,1),(108,1),(136,1),(141,1),(144,1),(145,1),(146,-1),(148,-1),(151,-1),(157,-1),(168,-1),(193,-1),(224,-1),(235,-1)],
  [(77,1),(112,1),(137,1),(142,1),(144,1),(145,1),(146,1),(147,-1),(149,-1),(153,-1),(160,-1),(174,-1),(202,-1),(229,-1),(235,-1)],
  [(80,1),(116,1),(138,1),(143,1),(145,1),(146,1),(147,1),(148,-1),(150,-1),(154,-1),(161,-1),(177,-1),(206,-1),(231,-1),(235,-1)]]
theorem verified : block 24 D=true := by decide +kernel
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (i j : Nat) (L : 24≤i) (U : i≤26) (G : i<j) (N : j<235)
    (e : (i,j)≠(0,2)) (f : (i,j)≠(18,140)) : residual (P i) (P j) p≠0 := by
  have Len : D.size=3 := rfl
  exact block_sound M p I O 24 D verified i j L
    (Nat.lt_of_le_of_lt U (by rw [Len]; decide)) G N e f

end A359009.CapFastThin235_24
