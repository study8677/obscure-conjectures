import FastTree133
import FastReducedQuadratic

namespace A359009.FastProof133_57
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices133 FastTree133
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(117,18068),(119,18068),(120,18074),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18013),(127,18013),(129,18013),(131,18013),(132,18013),(133,18013)],[(118,18070),(119,18073),(120,18074),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18014),(128,18014),(130,18013),(132,18013)],[(119,18071),(120,18074),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18015),(129,18015),(131,18015)],[(119,18073),(120,18074),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18082),(129,18016),(130,18016)],[(120,18074),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18082),(129,18083)],[(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18082)],[(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081)],[(123,18077),(124,18078),(125,18079),(126,18080)],[(124,18078),(125,18079)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 133 data special 57 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<133,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 57≤a) (B : a≤57) (ab : a<b) (bc : b<c) (cn : c<133)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 133 a b) :
    special a b c=true∨CutOrSingle 133 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 133 data P (tree_support P M) data_size data_wf special rows 57 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof133_57
