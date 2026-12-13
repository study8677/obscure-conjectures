import FastTree75
import FastReducedBool

namespace A359009.FastProof75_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices75 FastTree75
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(55,123),(60,123),(62,123),(63,137),(64,100),(65,100),(66,100),(68,100),(70,100),(71,100),(72,100),(73,100),(74,100),(75,100)],[(56,124),(60,124),(62,124),(63,137),(64,138),(65,101),(66,101),(67,101),(69,102),(71,102),(72,101),(73,101),(74,101)],[(56,126),(60,125),(62,125),(63,137),(64,138),(65,139),(66,102),(67,102),(68,102),(69,102),(71,103),(72,102),(73,102)],[(57,127),(61,126),(63,126),(64,138),(65,139),(66,140),(67,103),(68,103),(69,103),(70,103),(71,103),(72,103)],[(58,128),(62,127),(64,127),(65,139),(66,140),(67,141),(68,104),(69,104),(70,104),(71,104)],[(59,128),(62,128),(64,128),(66,128),(67,141),(68,142),(69,105),(70,105)],[(59,130),(62,129),(64,129),(66,129),(67,141),(68,142),(69,143)],[(60,131),(63,130),(65,130),(67,130),(68,142)],[(60,132),(63,131),(65,131),(67,131)],[(61,133),(64,132),(66,132)],[(62,134),(64,137),(65,139)],[(62,135),(64,137)],[(63,136)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 75 data special 24 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<75,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 24≤a) (B : a≤24) (ab : a<b) (bc : b<c) (cn : c<75)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 75 a b) :
    special a b c=true∨CutOrSingle 75 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 75 data P (tree_support P M) data_size data_wf special rows 24 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof75_24
