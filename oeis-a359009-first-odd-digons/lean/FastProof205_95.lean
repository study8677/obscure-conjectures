import FastTree205
import FastReducedQuadratic

namespace A359009.FastProof205_95
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices205 FastTree205
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(192,42626),(193,42627),(194,42628),(195,42629),(196,42630),(197,42631),(198,42632),(199,42633),(200,42531),(201,42531),(203,42531),(204,42531),(205,42531)],[(193,42627),(194,42628),(195,42629),(196,42630),(197,42631),(198,42632),(199,42633),(200,42634),(201,42532),(202,42532),(203,42532),(204,42532)],[(194,42628),(195,42629),(196,42630),(197,42631),(198,42632),(199,42633),(200,42634),(201,42635),(202,42533),(203,42533)],[(195,42629),(196,42630),(197,42631),(198,42632),(199,42633),(200,42634),(201,42635),(202,42636)],[(196,42630),(197,42631),(198,42632),(199,42633),(200,42634),(201,42635)],[(197,42631),(198,42632),(199,42633),(200,42634)],[(198,42632),(199,42633)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 205 data special 95 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<205,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 95≤a) (B : a≤95) (ab : a<b) (bc : b<c) (cn : c<205)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 205 a b) :
    special a b c=true∨CutOrSingle 205 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 205 data P (tree_support P M) data_size data_wf special rows 95 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof205_95
