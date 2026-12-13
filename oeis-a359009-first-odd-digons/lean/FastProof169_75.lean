import FastTree169
import FastReducedBool

namespace A359009.FastProof169_75
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices169 FastTree169
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(152,320),(153,321),(154,322),(155,323),(156,324),(157,325),(158,326),(159,327),(160,328),(161,329),(162,245),(163,245),(164,245),(165,245),(166,245),(167,245),(168,245),(169,245)],[(153,321),(154,322),(155,323),(156,324),(157,325),(158,326),(159,327),(160,328),(161,329),(162,330),(163,246),(164,246),(165,246),(166,246),(167,246),(168,246)],[(154,322),(155,323),(156,324),(157,325),(158,326),(159,327),(160,328),(161,329),(162,330),(163,331),(164,247),(165,247),(166,247),(167,247)],[(155,323),(156,324),(157,325),(158,326),(159,327),(160,328),(161,329),(162,330),(163,331),(164,332),(165,248),(166,248)],[(156,324),(157,325),(158,326),(159,327),(160,328),(161,329),(162,330),(163,331),(164,332),(165,333)],[(157,325),(158,326),(159,327),(160,328),(161,329),(162,330),(163,331),(164,332)],[(158,326),(159,327),(160,328),(161,329),(162,330),(163,331)],[(159,327),(160,328),(161,329),(162,330)],[(160,328),(161,329)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 169 data special 75 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<169,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 75≤a) (B : a≤75) (ab : a<b) (bc : b<c) (cn : c<169)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 169 a b) :
    special a b c=true∨CutOrSingle 169 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 169 data P (tree_support P M) data_size data_wf special rows 75 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof169_75
