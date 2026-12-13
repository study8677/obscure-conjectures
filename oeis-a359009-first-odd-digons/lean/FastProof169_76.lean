import FastTree169
import FastReducedBool

namespace A359009.FastProof169_76
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices169 FastTree169
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(154,322),(155,323),(156,324),(157,325),(158,326),(159,327),(160,328),(161,329),(162,330),(163,246),(164,246),(165,246),(166,246),(167,246),(168,246),(169,246)],[(155,323),(156,324),(157,325),(158,326),(159,327),(160,328),(161,329),(162,330),(163,331),(164,247),(165,247),(166,247),(167,247),(168,247)],[(156,324),(157,325),(158,326),(159,327),(160,328),(161,329),(162,330),(163,331),(164,332),(165,248),(166,248),(167,248)],[(157,325),(158,326),(159,327),(160,328),(161,329),(162,330),(163,331),(164,332),(165,333),(166,249)],[(158,326),(159,327),(160,328),(161,329),(162,330),(163,331),(164,332),(165,333)],[(159,327),(160,328),(161,329),(162,330),(163,331),(164,332)],[(160,328),(161,329),(162,330),(163,331)],[(161,329),(162,330)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 169 data special 76 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<169,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 76≤a) (B : a≤76) (ab : a<b) (bc : b<c) (cn : c<169)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 169 a b) :
    special a b c=true∨CutOrSingle 169 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 169 data P (tree_support P M) data_size data_wf special rows 76 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof169_76
