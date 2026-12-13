import FastTree173
import FastReducedBool

namespace A359009.FastProof173_79
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices173 FastTree173
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(160,332),(161,333),(162,334),(163,335),(164,336),(165,337),(166,338),(167,339),(168,253),(169,253),(170,253),(171,253),(172,253),(173,253)],[(161,333),(162,334),(163,335),(164,336),(165,337),(166,338),(167,339),(168,340),(169,254),(170,254),(171,254),(172,254)],[(162,334),(163,335),(164,336),(165,337),(166,338),(167,339),(168,340),(169,341),(170,255),(171,255)],[(163,335),(164,336),(165,337),(166,338),(167,339),(168,340),(169,341),(170,342)],[(164,336),(165,337),(166,338),(167,339),(168,340),(169,341)],[(165,337),(166,338),(167,339),(168,340)],[(166,338),(167,339)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 173 data special 79 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<173,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 79≤a) (B : a≤79) (ab : a<b) (bc : b<c) (cn : c<173)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 173 a b) :
    special a b c=true∨CutOrSingle 173 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 173 data P (tree_support P M) data_size data_wf special rows 79 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof173_79
