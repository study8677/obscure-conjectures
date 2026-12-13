import FastTree135
import FastReducedQuadratic

namespace A359009.FastProof135_57
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices135 FastTree135
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(117,18609),(119,18608),(121,18608),(122,18616),(123,18617),(124,18618),(125,18619),(126,18620),(127,18553),(128,18553),(130,18553),(132,18553),(134,18553),(135,18553)],[(118,18609),(120,18609),(122,18609),(123,18617),(124,18618),(125,18619),(126,18620),(127,18621),(128,18554),(129,18554),(131,18553),(133,18553),(134,18554)],[(119,18610),(121,18610),(123,18610),(124,18618),(125,18619),(126,18620),(127,18621),(128,18622),(129,18555),(130,18555),(132,18554),(133,18555)],[(120,18612),(122,18612),(123,18617),(124,18618),(125,18619),(126,18620),(127,18621),(128,18622),(129,18623),(130,18556),(131,18556),(132,18556)],[(121,18613),(123,18613),(124,18618),(125,18619),(126,18620),(127,18621),(128,18622),(129,18623),(130,18624),(131,18557)],[(122,18614),(123,18617),(124,18618),(125,18619),(126,18620),(127,18621),(128,18622),(129,18623),(130,18624)],[(122,18616),(123,18617),(124,18618),(125,18619),(126,18620),(127,18621),(128,18622),(129,18623)],[(123,18617),(124,18618),(125,18619),(126,18620),(127,18621),(128,18622)],[(124,18618),(125,18619),(126,18620),(127,18621)],[(125,18619),(126,18620)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 135 data special 57 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<135,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 57≤a) (B : a≤57) (ab : a<b) (bc : b<c) (cn : c<135)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 135 a b) :
    special a b c=true∨CutOrSingle 135 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 135 data P (tree_support P M) data_size data_wf special rows 57 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof135_57
