import FastTree137
import FastReducedQuadratic

namespace A359009.FastProof137_58
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices137 FastTree137
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(119,19159),(121,19158),(123,19158),(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19102),(130,19102),(132,19102),(134,19102),(136,19102),(137,19102)],[(120,19159),(122,19159),(124,19159),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19103),(131,19103),(133,19102),(135,19102),(136,19103)],[(121,19160),(123,19160),(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19104),(132,19104),(134,19103),(135,19104)],[(122,19162),(124,19162),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19105),(133,19105),(134,19105)],[(123,19163),(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19174),(133,19106)],[(124,19164),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173),(132,19174)],[(124,19166),(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172),(131,19173)],[(125,19167),(126,19168),(127,19169),(128,19170),(129,19171),(130,19172)],[(126,19168),(127,19169),(128,19170),(129,19171)],[(127,19169),(128,19170)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 137 data special 58 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<137,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 58≤a) (B : a≤58) (ab : a<b) (bc : b<c) (cn : c<137)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 137 a b) :
    special a b c=true∨CutOrSingle 137 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 137 data P (tree_support P M) data_size data_wf special rows 58 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof137_58
