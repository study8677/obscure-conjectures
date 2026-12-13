import FastTree205
import FastReducedQuadratic

namespace A359009.FastProof205_97
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices205 FastTree205
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(196,42630),(197,42631),(198,42632),(199,42633),(200,42634),(201,42635),(202,42533),(203,42533),(204,42533),(205,42533)],[(197,42631),(198,42632),(199,42633),(200,42634),(201,42635),(202,42636),(203,42534),(204,42534)],[(198,42632),(199,42633),(200,42634),(201,42635),(202,42636),(203,42637)],[(199,42633),(200,42634),(201,42635),(202,42636)],[(200,42634),(201,42635)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 205 data special 97 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<205,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 97≤a) (B : a≤97) (ab : a<b) (bc : b<c) (cn : c<205)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 205 a b) :
    special a b c=true∨CutOrSingle 205 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 205 data P (tree_support P M) data_size data_wf special rows 97 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof205_97
