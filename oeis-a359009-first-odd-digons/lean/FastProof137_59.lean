import FastTree137
import FastReducedQuadratic

namespace A359009.FastProof137_59
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices137 FastTree137
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(121,19161),(123,19161),(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19103),(131,19103),(133,19103),(135,19103),(136,19103),(137,19103)],[(122,19162),(123,19165),(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19104),(132,19104),(134,19103),(136,19103)],[(123,19163),(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19105),(133,19105),(135,19105)],[(123,19165),(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19174),(133,19106),(134,19106)],[(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19174),(133,19175)],[(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19174)],[(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173)],[(127,19169),(128,19170),(129,19171),(130,19172)],[(128,19170),(129,19171)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 137 data special 59 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<137,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 59≤a) (B : a≤59) (ab : a<b) (bc : b<c) (cn : c<137)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 137 a b) :
    special a b c=true∨CutOrSingle 137 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 137 data P (tree_support P M) data_size data_wf special rows 59 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof137_59
