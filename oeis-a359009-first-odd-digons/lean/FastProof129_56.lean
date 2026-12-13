import FastTree129
import FastReducedQuadratic

namespace A359009.FastProof129_56
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices129 FastTree129
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(114,17012),(115,17013),(116,17014),(117,17015),(118,17016),(119,17017),(120,17018),(121,17019),(122,17020),(123,16956),(124,16956),(126,16956),(128,16956),(129,16956)],[(115,17013),(116,17014),(117,17015),(118,17016),(119,17017),(120,17018),(121,17019),(122,17020),(123,17021),(124,16957),(125,16957),(127,16957),(128,16957)],[(116,17014),(117,17015),(118,17016),(119,17017),(120,17018),(121,17019),(122,17020),(123,17021),(124,17022),(125,16958),(126,16958),(127,16958)],[(117,17015),(118,17016),(119,17017),(120,17018),(121,17019),(122,17020),(123,17021),(124,17022),(125,17023),(126,16959)],[(118,17016),(119,17017),(120,17018),(121,17019),(122,17020),(123,17021),(124,17022),(125,17023)],[(119,17017),(120,17018),(121,17019),(122,17020),(123,17021),(124,17022)],[(120,17018),(121,17019),(122,17020),(123,17021)],[(121,17019),(122,17020)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 129 data special 56 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<129,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 56≤a) (B : a≤56) (ab : a<b) (bc : b<c) (cn : c<129)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 129 a b) :
    special a b c=true∨CutOrSingle 129 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 129 data P (tree_support P M) data_size data_wf special rows 56 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof129_56
