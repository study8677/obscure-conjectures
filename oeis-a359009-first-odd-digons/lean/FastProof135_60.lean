import FastTree135
import FastReducedQuadratic

namespace A359009.FastProof135_60
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices135 FastTree135
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(122,18616),(123,18617),(124,18618),(125,18619),(126,18620),(127,18621),(128,18622),(129,18623),(130,18556),(131,18556),(133,18556),(134,18556),(135,18556)],[(123,18617),(124,18618),(125,18619),(126,18620),(127,18621),(128,18622),(129,18623),(130,18624),(131,18557),(132,18557),(133,18557),(134,18557)],[(124,18618),(125,18619),(126,18620),(127,18621),(128,18622),(129,18623),(130,18624),(131,18625),(132,18558),(133,18558)],[(125,18619),(126,18620),(127,18621),(128,18622),(129,18623),(130,18624),(131,18625),(132,18626)],[(126,18620),(127,18621),(128,18622),(129,18623),(130,18624),(131,18625)],[(127,18621),(128,18622),(129,18623),(130,18624)],[(128,18622),(129,18623)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 135 data special 60 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<135,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 60≤a) (B : a≤60) (ab : a<b) (bc : b<c) (cn : c<135)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 135 a b) :
    special a b c=true∨CutOrSingle 135 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 135 data P (tree_support P M) data_size data_wf special rows 60 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof135_60
