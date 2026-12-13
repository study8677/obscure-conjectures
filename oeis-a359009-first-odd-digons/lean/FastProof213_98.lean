import FastTree213
import FastReducedQuadratic

namespace A359009.FastProof213_98
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices213 FastTree213
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(198,45992),(199,45993),(200,45994),(201,45995),(202,45996),(203,45997),(204,45998),(205,45999),(206,46000),(207,45894),(208,45894),(210,45894),(212,45894),(213,45894)],[(199,45993),(200,45994),(201,45995),(202,45996),(203,45997),(204,45998),(205,45999),(206,46000),(207,46001),(208,45895),(209,45895),(211,45895),(212,45895)],[(200,45994),(201,45995),(202,45996),(203,45997),(204,45998),(205,45999),(206,46000),(207,46001),(208,46002),(209,45896),(210,45896),(211,45896)],[(201,45995),(202,45996),(203,45997),(204,45998),(205,45999),(206,46000),(207,46001),(208,46002),(209,46003),(210,45897)],[(202,45996),(203,45997),(204,45998),(205,45999),(206,46000),(207,46001),(208,46002),(209,46003)],[(203,45997),(204,45998),(205,45999),(206,46000),(207,46001),(208,46002)],[(204,45998),(205,45999),(206,46000),(207,46001)],[(205,45999),(206,46000)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 213 data special 98 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<213,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 98≤a) (B : a≤98) (ab : a<b) (bc : b<c) (cn : c<213)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 213 a b) :
    special a b c=true∨CutOrSingle 213 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 213 data P (tree_support P M) data_size data_wf special rows 98 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof213_98
