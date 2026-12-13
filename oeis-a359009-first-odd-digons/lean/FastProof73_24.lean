import FastTree73
import FastReducedBool

namespace A359009.FastProof73_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices73 FastTree73
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(54,122),(58,121),(60,121),(61,133),(62,134),(63,98),(64,98),(65,98),(67,99),(69,99),(70,98),(71,98),(72,98),(73,98)],[(55,123),(59,122),(61,122),(62,134),(63,135),(64,99),(65,99),(66,99),(67,99),(68,99),(69,99),(70,99),(71,99),(72,99)],[(56,124),(59,129),(61,123),(62,134),(63,135),(64,136),(65,100),(66,100),(67,100),(68,100),(69,100),(70,100),(71,100)],[(57,124),(60,124),(62,124),(63,135),(64,136),(65,137),(66,101),(67,101),(68,101),(69,101),(70,101)],[(57,126),(60,125),(62,125),(63,135),(64,136),(65,137),(66,138),(67,102),(68,102),(69,102)],[(58,127),(61,126),(63,126),(64,136),(65,137),(66,138),(67,139),(68,103)],[(59,127),(62,127),(64,127),(65,137),(66,138),(67,139)],[(59,129),(62,128),(64,128),(65,137),(66,138)],[(60,130),(62,133),(64,129),(65,137)],[(61,130),(63,130),(64,136)],[(61,132),(63,134)],[(62,133)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 73 data special 24 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<73,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 24≤a) (B : a≤24) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 73 data P (tree_support P M) data_size data_wf special rows 24 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof73_24
