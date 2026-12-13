import FastTree173
import FastReducedBool

namespace A359009.FastProof173_77
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices173 FastTree173
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(156,328),(157,329),(158,330),(159,331),(160,332),(161,333),(162,334),(163,335),(164,336),(165,337),(166,251),(167,251),(168,251),(169,251),(170,251),(171,251),(172,251),(173,251)],[(157,329),(158,330),(159,331),(160,332),(161,333),(162,334),(163,335),(164,336),(165,337),(166,338),(167,252),(168,252),(169,252),(170,252),(171,252),(172,252)],[(158,330),(159,331),(160,332),(161,333),(162,334),(163,335),(164,336),(165,337),(166,338),(167,339),(168,253),(169,253),(170,253),(171,253)],[(159,331),(160,332),(161,333),(162,334),(163,335),(164,336),(165,337),(166,338),(167,339),(168,340),(169,254),(170,254)],[(160,332),(161,333),(162,334),(163,335),(164,336),(165,337),(166,338),(167,339),(168,340),(169,341)],[(161,333),(162,334),(163,335),(164,336),(165,337),(166,338),(167,339),(168,340)],[(162,334),(163,335),(164,336),(165,337),(166,338),(167,339)],[(163,335),(164,336),(165,337),(166,338)],[(164,336),(165,337)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 173 data special 77 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<173,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 77≤a) (B : a≤77) (ab : a<b) (bc : b<c) (cn : c<173)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 173 a b) :
    special a b c=true∨CutOrSingle 173 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 173 data P (tree_support P M) data_size data_wf special rows 77 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof173_77
