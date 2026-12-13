import FastTree131
import FastReducedQuadratic

namespace A359009.FastProof131_55
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices131 FastTree131
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(113,17534),(115,17532),(117,17532),(118,17540),(119,17541),(120,17542),(121,17543),(122,17544),(123,17479),(124,17479),(126,17479),(128,17479),(130,17479),(131,17479)],[(114,17534),(116,17533),(118,17533),(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17480),(125,17480),(127,17479),(129,17479),(130,17480)],[(115,17534),(117,17534),(119,17534),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17481),(126,17481),(128,17480),(129,17481)],[(116,17535),(118,17535),(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17547),(126,17482),(127,17482),(128,17482)],[(117,17537),(119,17537),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17547),(126,17548),(127,17483)],[(118,17538),(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17547),(126,17548)],[(118,17540),(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546),(125,17547)],[(119,17541),(120,17542),(121,17543),(122,17544),(123,17545),(124,17546)],[(120,17542),(121,17543),(122,17544),(123,17545)],[(121,17543),(122,17544)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 131 data special 55 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<131,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 55≤a) (B : a≤55) (ab : a<b) (bc : b<c) (cn : c<131)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 131 a b) :
    special a b c=true∨CutOrSingle 131 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 131 data P (tree_support P M) data_size data_wf special rows 55 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof131_55
