import FastTree123
import FastReducedQuadratic

namespace A359009.FastProof123_51
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices123 FastTree123
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(106,15476),(108,15476),(110,15476),(111,15485),(112,15486),(113,15487),(114,15488),(115,15427),(116,15427),(118,15427),(120,15427),(122,15427),(123,15427)],[(106,15479),(108,15477),(110,15477),(111,15485),(112,15486),(113,15487),(114,15488),(115,15489),(116,15428),(117,15428),(119,15427),(121,15427),(122,15428)],[(107,15479),(109,15478),(111,15478),(112,15486),(113,15487),(114,15488),(115,15489),(116,15490),(117,15429),(118,15429),(120,15428),(121,15429)],[(108,15479),(110,15479),(112,15479),(113,15487),(114,15488),(115,15489),(116,15490),(117,15491),(118,15430),(119,15430),(120,15430)],[(109,15480),(111,15480),(112,15486),(113,15487),(114,15488),(115,15489),(116,15490),(117,15491),(118,15492),(119,15431)],[(110,15482),(112,15482),(113,15487),(114,15488),(115,15489),(116,15490),(117,15491),(118,15492)],[(111,15483),(112,15486),(113,15487),(114,15488),(115,15489),(116,15490),(117,15491)],[(111,15485),(112,15486),(113,15487),(114,15488),(115,15489),(116,15490)],[(112,15486),(113,15487),(114,15488),(115,15489)],[(113,15487),(114,15488)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 123 data special 51 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<123,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 51≤a) (B : a≤51) (ab : a<b) (bc : b<c) (cn : c<123)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 123 a b) :
    special a b c=true∨CutOrSingle 123 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 123 data P (tree_support P M) data_size data_wf special rows 51 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof123_51
