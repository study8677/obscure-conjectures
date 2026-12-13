import FastTree133
import FastReducedQuadratic

namespace A359009.FastProof133_56
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices133 FastTree133
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(115,18068),(117,18066),(119,18066),(120,18074),(121,18075),(122,18076),(123,18077),(124,18078),(125,18012),(126,18012),(128,18012),(130,18012),(132,18012),(133,18012)],[(116,18068),(118,18067),(120,18067),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18013),(127,18013),(129,18012),(131,18012),(132,18013)],[(117,18068),(119,18068),(121,18068),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18014),(128,18014),(130,18013),(131,18014)],[(118,18070),(120,18070),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18015),(129,18015),(130,18015)],[(119,18071),(121,18071),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18082),(129,18016)],[(120,18072),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081),(128,18082)],[(120,18074),(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080),(127,18081)],[(121,18075),(122,18076),(123,18077),(124,18078),(125,18079),(126,18080)],[(122,18076),(123,18077),(124,18078),(125,18079)],[(123,18077),(124,18078)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 133 data special 56 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<133,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 56≤a) (B : a≤56) (ab : a<b) (bc : b<c) (cn : c<133)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 133 a b) :
    special a b c=true∨CutOrSingle 133 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 133 data P (tree_support P M) data_size data_wf special rows 56 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof133_56
