import FastTree73
import FastReducedBool

namespace A359009.FastProof73_23
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices73 FastTree73
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(53,119),(58,119),(60,119),(61,133),(62,97),(63,97),(64,97),(66,97),(68,97),(69,97),(70,97),(71,97),(72,97),(73,97)],[(54,120),(58,120),(60,120),(61,133),(62,134),(63,98),(64,98),(65,98),(67,99),(69,99),(70,98),(71,98),(72,98)],[(54,122),(58,121),(60,121),(61,133),(62,134),(63,135),(64,99),(65,99),(66,99),(67,99),(69,100),(70,99),(71,99)],[(55,123),(59,122),(61,122),(62,134),(63,135),(64,136),(65,100),(66,100),(67,100),(68,100),(69,100),(70,100)],[(56,124),(60,123),(62,123),(63,135),(64,136),(65,137),(66,101),(67,101),(68,101),(69,101)],[(57,124),(60,124),(62,124),(64,124),(65,137),(66,138),(67,102),(68,102)],[(58,125),(61,125),(63,125),(64,136),(65,137),(66,138),(67,139)],[(58,127),(61,126),(63,126),(65,126),(66,138)],[(59,127),(62,127),(64,127),(65,137)],[(59,129),(62,128),(64,128)],[(60,130),(62,133),(63,135)],[(61,130),(62,133)],[(61,132)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 73 data special 23 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<73,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 23≤a) (B : a≤23) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 73 data P (tree_support P M) data_size data_wf special rows 23 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof73_23
