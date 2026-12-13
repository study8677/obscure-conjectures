import FastTree71
import FastReducedBool

namespace A359009.FastProof71_25
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices71 FastTree71
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(55,122),(58,121),(60,121),(61,131),(62,132),(63,97),(64,97),(65,97),(66,97),(67,97),(68,97),(69,97),(70,97),(71,97)],[(56,123),(59,122),(61,122),(62,132),(63,133),(64,98),(65,98),(66,98),(67,98),(68,98),(69,98),(70,98)],[(57,123),(59,123),(61,123),(62,132),(63,133),(64,134),(65,99),(66,99),(67,99),(68,99),(69,99)],[(57,125),(59,128),(61,124),(62,132),(63,133),(64,134),(65,135),(66,100),(67,100),(68,100)],[(58,126),(60,129),(62,125),(63,133),(64,134),(65,135),(66,136),(67,101)],[(58,127),(60,129),(62,126),(63,133),(64,134),(65,135),(66,136)],[(59,128),(61,127),(63,127),(64,134),(65,135)],[(60,129),(62,128),(63,133),(64,134)],[(61,130),(63,129)],[(62,130)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 71 data special 25 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<71,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 25≤a) (B : a≤25) (ab : a<b) (bc : b<c) (cn : c<71)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 71 a b) :
    special a b c=true∨CutOrSingle 71 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 71 data P (tree_support P M) data_size data_wf special rows 25 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof71_25
