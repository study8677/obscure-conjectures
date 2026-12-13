import FastTree131
import FastReducedQuadratic

namespace A359009.FastProof131_60
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices131 FastTree131
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(122,17544),(123,17545),(124,17546),(125,17547),(126,17548),(127,17549),(128,17484),(129,17484),(130,17484),(131,17484)],[(123,17545),(124,17546),(125,17547),(126,17548),(127,17549),(128,17550),(129,17485),(130,17485)],[(124,17546),(125,17547),(126,17548),(127,17549),(128,17550),(129,17551)],[(125,17547),(126,17548),(127,17549),(128,17550)],[(126,17548),(127,17549)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 131 data special 60 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<131,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 60≤a) (B : a≤60) (ab : a<b) (bc : b<c) (cn : c<131)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 131 a b) :
    special a b c=true∨CutOrSingle 131 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 131 data P (tree_support P M) data_size data_wf special rows 60 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof131_60
