import FastTree145
import FastReducedQuadratic

namespace A359009.FastProof145_63
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices145 FastTree145
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(129,21441),(130,21444),(131,21445),(132,21446),(133,21447),(134,21448),(135,21449),(136,21450),(137,21451),(138,21379),(139,21379),(141,21379),(143,21379),(145,21380)],[(130,21442),(131,21445),(132,21446),(133,21447),(134,21448),(135,21449),(136,21450),(137,21451),(138,21452),(139,21380),(140,21380),(142,21379),(144,21379)],[(130,21444),(131,21445),(132,21446),(133,21447),(134,21448),(135,21449),(136,21450),(137,21451),(138,21452),(139,21453),(140,21381),(141,21381),(143,21381)],[(131,21445),(132,21446),(133,21447),(134,21448),(135,21449),(136,21450),(137,21451),(138,21452),(139,21453),(140,21454),(141,21382),(142,21382)],[(132,21446),(133,21447),(134,21448),(135,21449),(136,21450),(137,21451),(138,21452),(139,21453),(140,21454),(141,21455)],[(133,21447),(134,21448),(135,21449),(136,21450),(137,21451),(138,21452),(139,21453),(140,21454)],[(134,21448),(135,21449),(136,21450),(137,21451),(138,21452),(139,21453)],[(135,21449),(136,21450),(137,21451),(138,21452)],[(136,21450),(137,21451)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 145 data special 63 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<145,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 63≤a) (B : a≤63) (ab : a<b) (bc : b<c) (cn : c<145)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 145 a b) :
    special a b c=true∨CutOrSingle 145 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 145 data P (tree_support P M) data_size data_wf special rows 63 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof145_63
