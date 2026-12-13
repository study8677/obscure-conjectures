import FastTree127
import FastReducedQuadratic

namespace A359009.FastProof127_53
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices127 FastTree127
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(109,16490),(111,16489),(113,16488),(114,16496),(115,16497),(116,16498),(117,16499),(118,16500),(119,16437),(120,16437),(122,16437),(124,16437),(126,16437),(127,16437)],[(110,16490),(112,16489),(114,16489),(115,16497),(116,16498),(117,16499),(118,16500),(119,16501),(120,16438),(121,16438),(123,16437),(125,16437),(126,16438)],[(111,16490),(113,16490),(115,16490),(116,16498),(117,16499),(118,16500),(119,16501),(120,16502),(121,16439),(122,16439),(124,16438),(125,16439)],[(112,16491),(114,16491),(116,16491),(117,16499),(118,16500),(119,16501),(120,16502),(121,16503),(122,16440),(123,16440),(124,16440)],[(113,16493),(115,16493),(116,16498),(117,16499),(118,16500),(119,16501),(120,16502),(121,16503),(122,16504),(123,16441)],[(114,16494),(115,16497),(116,16498),(117,16499),(118,16500),(119,16501),(120,16502),(121,16503),(122,16504)],[(115,16495),(116,16498),(117,16499),(118,16500),(119,16501),(120,16502),(121,16503)],[(115,16497),(116,16498),(117,16499),(118,16500),(119,16501),(120,16502)],[(116,16498),(117,16499),(118,16500),(119,16501)],[(117,16499),(118,16500)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 127 data special 53 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<127,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 53≤a) (B : a≤53) (ab : a<b) (bc : b<c) (cn : c<127)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 127 a b) :
    special a b c=true∨CutOrSingle 127 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 127 data P (tree_support P M) data_size data_wf special rows 53 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof127_53
