import FastTree129
import FastReducedQuadratic

namespace A359009.FastProof129_54
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices129 FastTree129
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(111,17008),(113,17006),(115,17006),(116,17014),(117,17015),(118,17016),(119,17017),(120,17018),(121,16954),(122,16954),(124,16954),(126,16954),(128,16954),(129,16954)],[(112,17008),(114,17007),(116,17007),(117,17015),(118,17016),(119,17017),(120,17018),(121,17019),(122,16955),(123,16955),(125,16954),(127,16954),(128,16955)],[(113,17008),(115,17008),(117,17008),(118,17016),(119,17017),(120,17018),(121,17019),(122,17020),(123,16956),(124,16956),(126,16955),(127,16956)],[(114,17009),(116,17009),(117,17015),(118,17016),(119,17017),(120,17018),(121,17019),(122,17020),(123,17021),(124,16957),(125,16957),(126,16957)],[(115,17011),(117,17011),(118,17016),(119,17017),(120,17018),(121,17019),(122,17020),(123,17021),(124,17022),(125,16958)],[(116,17012),(117,17015),(118,17016),(119,17017),(120,17018),(121,17019),(122,17020),(123,17021),(124,17022)],[(116,17014),(117,17015),(118,17016),(119,17017),(120,17018),(121,17019),(122,17020),(123,17021)],[(117,17015),(118,17016),(119,17017),(120,17018),(121,17019),(122,17020)],[(118,17016),(119,17017),(120,17018),(121,17019)],[(119,17017),(120,17018)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 129 data special 54 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<129,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 54≤a) (B : a≤54) (ab : a<b) (bc : b<c) (cn : c<129)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 129 a b) :
    special a b c=true∨CutOrSingle 129 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 129 data P (tree_support P M) data_size data_wf special rows 54 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof129_54
