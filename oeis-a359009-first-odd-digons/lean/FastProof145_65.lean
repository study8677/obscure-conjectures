import FastTree145
import FastReducedQuadratic

namespace A359009.FastProof145_65
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices145 FastTree145
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(132,21446),(133,21447),(134,21448),(135,21449),(136,21450),(137,21451),(138,21452),(139,21453),(140,21381),(141,21381),(143,21381),(144,21381),(145,21381)],[(133,21447),(134,21448),(135,21449),(136,21450),(137,21451),(138,21452),(139,21453),(140,21454),(141,21382),(142,21382),(143,21382),(144,21382)],[(134,21448),(135,21449),(136,21450),(137,21451),(138,21452),(139,21453),(140,21454),(141,21455),(142,21383),(143,21383)],[(135,21449),(136,21450),(137,21451),(138,21452),(139,21453),(140,21454),(141,21455),(142,21456)],[(136,21450),(137,21451),(138,21452),(139,21453),(140,21454),(141,21455)],[(137,21451),(138,21452),(139,21453),(140,21454)],[(138,21452),(139,21453)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 145 data special 65 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<145,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 65≤a) (B : a≤65) (ab : a<b) (bc : b<c) (cn : c<145)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 145 a b) :
    special a b c=true∨CutOrSingle 145 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 145 data P (tree_support P M) data_size data_wf special rows 65 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof145_65
