import FastTree137
import FastReducedQuadratic

namespace A359009.FastProof137_60
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices137 FastTree137
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(122,19164),(123,19165),(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19104),(132,19104),(134,19104),(136,19104),(137,19104)],[(123,19165),(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19105),(133,19105),(135,19105),(136,19105)],[(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19174),(133,19106),(134,19106),(135,19106)],[(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19174),(133,19175),(134,19107)],[(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19174),(133,19175)],[(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19174)],[(128,19170),(129,19171),(130,19172),(131,19173)],[(129,19171),(130,19172)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 137 data special 60 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<137,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 60≤a) (B : a≤60) (ab : a<b) (bc : b<c) (cn : c<137)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 137 a b) :
    special a b c=true∨CutOrSingle 137 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 137 data P (tree_support P M) data_size data_wf special rows 60 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof137_60
