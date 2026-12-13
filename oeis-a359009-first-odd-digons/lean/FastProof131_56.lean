import FastTree131
import FastReducedQuadratic

namespace A359009.FastProof131_56
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices131 FastTree131
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(115,17534),(117,17534),(118,17540),(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17480),(125,17480),(127,17480),(129,17480),(130,17480),(131,17480)],[(116,17536),(118,17536),(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17481),(126,17481),(128,17480),(130,17480)],[(117,17537),(118,17540),(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17547),(126,17482),(127,17482),(129,17482)],[(117,17539),(118,17540),(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17547),(126,17548),(127,17483),(128,17483)],[(118,17540),(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17547),(126,17548),(127,17549)],[(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17547),(126,17548)],[(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17547)],[(121,17543),(122,17544),(123,17545),(124,17546)],[(122,17544),(123,17545)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 131 data special 56 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<131,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 56≤a) (B : a≤56) (ab : a<b) (bc : b<c) (cn : c<131)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 131 a b) :
    special a b c=true∨CutOrSingle 131 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 131 data P (tree_support P M) data_size data_wf special rows 56 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof131_56
