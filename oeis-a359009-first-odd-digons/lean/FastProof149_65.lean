import FastTree149
import FastReducedQuadratic

namespace A359009.FastProof149_65
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices149 FastTree149
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(133,22629),(134,22632),(135,22633),(136,22634),(137,22635),(138,22636),(139,22637),(140,22638),(141,22639),(142,22565),(143,22565),(145,22565),(147,22565),(149,22566)],[(133,22631),(134,22632),(135,22633),(136,22634),(137,22635),(138,22636),(139,22637),(140,22638),(141,22639),(142,22640),(143,22566),(144,22566),(146,22565),(148,22565)],[(134,22632),(135,22633),(136,22634),(137,22635),(138,22636),(139,22637),(140,22638),(141,22639),(142,22640),(143,22641),(144,22567),(145,22567),(147,22567)],[(135,22633),(136,22634),(137,22635),(138,22636),(139,22637),(140,22638),(141,22639),(142,22640),(143,22641),(144,22642),(145,22568),(146,22568)],[(136,22634),(137,22635),(138,22636),(139,22637),(140,22638),(141,22639),(142,22640),(143,22641),(144,22642),(145,22643)],[(137,22635),(138,22636),(139,22637),(140,22638),(141,22639),(142,22640),(143,22641),(144,22642)],[(138,22636),(139,22637),(140,22638),(141,22639),(142,22640),(143,22641)],[(139,22637),(140,22638),(141,22639),(142,22640)],[(140,22638),(141,22639)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 149 data special 65 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<149,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 65≤a) (B : a≤65) (ab : a<b) (bc : b<c) (cn : c<149)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 149 a b) :
    special a b c=true∨CutOrSingle 149 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 149 data P (tree_support P M) data_size data_wf special rows 65 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof149_65
