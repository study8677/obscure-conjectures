import FastTree129
import FastReducedQuadratic

namespace A359009.FastProof129_59
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices129 FastTree129
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(120,17018),(121,17019),(122,17020),(123,17021),(124,17022),(125,17023),(126,16959),(127,16959),(128,16959),(129,16959)],[(121,17019),(122,17020),(123,17021),(124,17022),(125,17023),(126,17024),(127,16960),(128,16960)],[(122,17020),(123,17021),(124,17022),(125,17023),(126,17024),(127,17025)],[(123,17021),(124,17022),(125,17023),(126,17024)],[(124,17022),(125,17023)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 129 data special 59 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<129,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 59≤a) (B : a≤59) (ab : a<b) (bc : b<c) (cn : c<129)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 129 a b) :
    special a b c=true∨CutOrSingle 129 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 129 data P (tree_support P M) data_size data_wf special rows 59 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof129_59
