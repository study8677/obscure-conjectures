import FastTree211
import FastReducedQuadratic

namespace A359009.FastProof211_97
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices211 FastTree211
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(196,45138),(197,45139),(198,45140),(199,45141),(200,45142),(201,45143),(202,45144),(203,45145),(204,45146),(205,45041),(206,45041),(208,45041),(210,45041),(211,45041)],[(197,45139),(198,45140),(199,45141),(200,45142),(201,45143),(202,45144),(203,45145),(204,45146),(205,45147),(206,45042),(207,45042),(209,45042),(210,45042)],[(198,45140),(199,45141),(200,45142),(201,45143),(202,45144),(203,45145),(204,45146),(205,45147),(206,45148),(207,45043),(208,45043),(209,45043)],[(199,45141),(200,45142),(201,45143),(202,45144),(203,45145),(204,45146),(205,45147),(206,45148),(207,45149),(208,45044)],[(200,45142),(201,45143),(202,45144),(203,45145),(204,45146),(205,45147),(206,45148),(207,45149)],[(201,45143),(202,45144),(203,45145),(204,45146),(205,45147),(206,45148)],[(202,45144),(203,45145),(204,45146),(205,45147)],[(203,45145),(204,45146)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 211 data special 97 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<211,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 97≤a) (B : a≤97) (ab : a<b) (bc : b<c) (cn : c<211)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 211 a b) :
    special a b c=true∨CutOrSingle 211 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 211 data P (tree_support P M) data_size data_wf special rows 97 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof211_97
