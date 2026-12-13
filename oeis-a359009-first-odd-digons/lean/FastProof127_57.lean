import FastTree127
import FastReducedQuadratic

namespace A359009.FastProof127_57
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices127 FastTree127
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(116,16498),(117,16499),(118,16500),(119,16501),(120,16502),(121,16503),(122,16504),(123,16441),(124,16441),(125,16441),(126,16441),(127,16441)],[(117,16499),(118,16500),(119,16501),(120,16502),(121,16503),(122,16504),(123,16505),(124,16442),(125,16442),(126,16442)],[(118,16500),(119,16501),(120,16502),(121,16503),(122,16504),(123,16505),(124,16506),(125,16443)],[(119,16501),(120,16502),(121,16503),(122,16504),(123,16505),(124,16506)],[(120,16502),(121,16503),(122,16504),(123,16505)],[(121,16503),(122,16504)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 127 data special 57 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<127,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 57≤a) (B : a≤57) (ab : a<b) (bc : b<c) (cn : c<127)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 127 a b) :
    special a b c=true∨CutOrSingle 127 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 127 data P (tree_support P M) data_size data_wf special rows 57 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof127_57
