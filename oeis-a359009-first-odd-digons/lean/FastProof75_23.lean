import FastTree75
import FastReducedBool

namespace A359009.FastProof75_23
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices75 FastTree75
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(53,122),(58,121),(60,121),(61,135),(62,136),(63,99),(64,99),(66,100),(68,99),(70,99),(71,99),(72,99),(73,99),(74,99),(75,99)],[(54,123),(59,122),(61,122),(62,136),(63,137),(64,100),(65,100),(66,100),(68,100),(70,100),(71,100),(72,100),(73,100),(74,100)],[(55,123),(60,123),(62,123),(63,137),(64,138),(65,101),(66,101),(67,101),(69,102),(71,101),(72,101),(73,101)],[(56,124),(60,124),(62,124),(63,137),(64,138),(65,139),(66,102),(67,102),(68,102),(69,102),(71,103),(72,102)],[(56,126),(61,125),(63,125),(64,138),(65,139),(66,140),(67,103),(68,103),(69,103),(70,103),(71,103)],[(57,127),(61,126),(63,126),(65,126),(66,140),(67,141),(68,104),(69,104),(70,104)],[(58,128),(62,127),(64,127),(66,127),(67,141),(68,142),(69,105)],[(59,128),(62,128),(64,128),(66,128),(67,141),(68,142)],[(59,130),(62,129),(65,129),(67,129)],[(60,131),(63,130),(65,130),(66,140)],[(61,131),(64,131),(65,139)],[(61,133),(64,132)],[(62,133),(63,136)],[(62,135)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 75 data special 23 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<75,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 23≤a) (B : a≤23) (ab : a<b) (bc : b<c) (cn : c<75)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 75 a b) :
    special a b c=true∨CutOrSingle 75 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 75 data P (tree_support P M) data_size data_wf special rows 23 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof75_23
