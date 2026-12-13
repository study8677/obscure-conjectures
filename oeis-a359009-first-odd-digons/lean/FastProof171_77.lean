import FastTree171
import FastReducedBool

namespace A359009.FastProof171_77
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices171 FastTree171
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(156,326),(157,327),(158,328),(159,329),(160,330),(161,331),(162,332),(163,333),(164,334),(165,249),(166,249),(167,249),(168,249),(169,249),(170,249),(171,249)],[(157,327),(158,328),(159,329),(160,330),(161,331),(162,332),(163,333),(164,334),(165,335),(166,250),(167,250),(168,250),(169,250),(170,250)],[(158,328),(159,329),(160,330),(161,331),(162,332),(163,333),(164,334),(165,335),(166,336),(167,251),(168,251),(169,251)],[(159,329),(160,330),(161,331),(162,332),(163,333),(164,334),(165,335),(166,336),(167,337),(168,252)],[(160,330),(161,331),(162,332),(163,333),(164,334),(165,335),(166,336),(167,337)],[(161,331),(162,332),(163,333),(164,334),(165,335),(166,336)],[(162,332),(163,333),(164,334),(165,335)],[(163,333),(164,334)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 171 data special 77 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<171,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 77≤a) (B : a≤77) (ab : a<b) (bc : b<c) (cn : c<171)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 171 a b) :
    special a b c=true∨CutOrSingle 171 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 171 data P (tree_support P M) data_size data_wf special rows 77 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof171_77
