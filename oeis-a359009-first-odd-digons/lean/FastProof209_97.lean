import FastTree209
import FastReducedQuadratic

namespace A359009.FastProof209_97
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices209 FastTree209
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(196,44294),(197,44295),(198,44296),(199,44297),(200,44298),(201,44299),(202,44300),(203,44301),(204,44197),(205,44197),(207,44197),(208,44197),(209,44197)],[(197,44295),(198,44296),(199,44297),(200,44298),(201,44299),(202,44300),(203,44301),(204,44302),(205,44198),(206,44198),(207,44198),(208,44198)],[(198,44296),(199,44297),(200,44298),(201,44299),(202,44300),(203,44301),(204,44302),(205,44303),(206,44199),(207,44199)],[(199,44297),(200,44298),(201,44299),(202,44300),(203,44301),(204,44302),(205,44303),(206,44304)],[(200,44298),(201,44299),(202,44300),(203,44301),(204,44302),(205,44303)],[(201,44299),(202,44300),(203,44301),(204,44302)],[(202,44300),(203,44301)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 209 data special 97 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<209,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 97≤a) (B : a≤97) (ab : a<b) (bc : b<c) (cn : c<209)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 209 a b) :
    special a b c=true∨CutOrSingle 209 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 209 data P (tree_support P M) data_size data_wf special rows 97 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof209_97
