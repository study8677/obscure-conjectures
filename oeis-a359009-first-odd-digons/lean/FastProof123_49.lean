import FastTree123
import FastReducedQuadratic

namespace A359009.FastProof123_49
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices123 FastTree123
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(103,15472),(106,15472),(108,15472),(109,15483),(110,15484),(111,15485),(112,15486),(113,15425),(115,15426),(117,15427),(119,15425),(121,15425),(122,15425),(123,15425)],[(103,15473),(106,15473),(108,15474),(110,15473),(111,15485),(112,15486),(113,15487),(114,15426),(115,15426),(117,15425),(119,15427),(121,15425),(122,15426)],[(104,15474),(107,15474),(109,15474),(111,15474),(112,15486),(113,15487),(114,15488),(115,15427),(116,15427),(118,15426),(120,15426),(121,15427)],[(105,15475),(108,15475),(110,15475),(111,15485),(112,15486),(113,15487),(114,15488),(115,15489),(116,15428),(117,15428),(119,15427),(120,15428)],[(106,15476),(108,15476),(110,15476),(112,15476),(113,15487),(114,15488),(115,15489),(116,15490),(117,15429),(118,15429),(119,15429)],[(107,15477),(109,15477),(111,15477),(113,15477),(114,15488),(115,15489),(116,15490),(117,15491),(118,15430)],[(108,15478),(110,15478),(112,15478),(113,15487),(114,15488),(115,15489),(116,15490),(117,15491)],[(108,15480),(110,15479),(112,15479),(114,15479),(115,15489),(116,15490)],[(109,15480),(111,15480),(113,15480),(114,15488),(115,15489)],[(110,15481),(112,15481),(114,15481)],[(111,15483),(113,15483)],[(112,15484)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 123 data special 49 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<123,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 49≤a) (B : a≤49) (ab : a<b) (bc : b<c) (cn : c<123)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 123 a b) :
    special a b c=true∨CutOrSingle 123 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 123 data P (tree_support P M) data_size data_wf special rows 49 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof123_49
