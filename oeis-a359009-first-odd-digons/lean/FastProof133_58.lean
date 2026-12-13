import FastTree133
import FastReducedQuadratic

namespace A359009.FastProof133_58
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices133 FastTree133
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(118,18072),(119,18073),(120,18074),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18014),(128,18014),(130,18014),(132,18014),(133,18014)],[(119,18073),(120,18074),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18015),(129,18015),(131,18015),(132,18015)],[(120,18074),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18082),(129,18016),(130,18016),(131,18016)],[(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18082),(129,18083),(130,18017)],[(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18082),(129,18083)],[(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18082)],[(124,18078),(125,18079),(126,18080),(127,18081)],[(125,18079),(126,18080)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 133 data special 58 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<133,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 58≤a) (B : a≤58) (ab : a<b) (bc : b<c) (cn : c<133)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 133 a b) :
    special a b c=true∨CutOrSingle 133 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 133 data P (tree_support P M) data_size data_wf special rows 58 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof133_58
