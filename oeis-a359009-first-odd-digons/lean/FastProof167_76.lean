import FastTree167
import FastReducedFactored

namespace A359009.FastProof167_76
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices167 FastTree167
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(154,320),(155,321),(156,322),(157,323),(158,324),(159,325),(160,326),(161,327),(162,244),(163,244),(164,244),(165,244),(166,244),(167,244)],[(155,321),(156,322),(157,323),(158,324),(159,325),(160,326),(161,327),(162,328),(163,245),(164,245),(165,245),(166,245)],[(156,322),(157,323),(158,324),(159,325),(160,326),(161,327),(162,328),(163,329),(164,246),(165,246)],[(157,323),(158,324),(159,325),(160,326),(161,327),(162,328),(163,329),(164,330)],[(158,324),(159,325),(160,326),(161,327),(162,328),(163,329)],[(159,325),(160,326),(161,327),(162,328)],[(160,326),(161,327)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 167 data special 76 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<167,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 76≤a) (B : a≤76) (ab : a<b) (bc : b<c) (cn : c<167)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 167 a b) :
    special a b c=true∨CutOrSingle 167 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 167 data P (tree_support P M) data_size data_wf special rows 76 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof167_76
