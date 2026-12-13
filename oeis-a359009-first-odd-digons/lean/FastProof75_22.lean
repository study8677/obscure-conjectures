import FastTree75
import FastReducedBool

namespace A359009.FastProof75_22
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices75 FastTree75
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(51,121),(57,119),(60,119),(61,135),(62,98),(63,98),(65,98),(67,98),(69,98),(70,98),(71,98),(72,98),(73,98),(74,98),(75,98)],[(52,121),(58,120),(60,120),(61,135),(62,136),(63,99),(64,99),(66,100),(68,98),(70,98),(71,99),(72,99),(73,99),(74,99)],[(53,122),(59,121),(61,134),(62,136),(63,137),(64,100),(65,100),(66,100),(68,100),(70,100),(72,101),(73,100)],[(54,123),(60,122),(62,122),(63,137),(64,138),(65,101),(66,101),(67,101),(69,102),(71,101),(72,101)],[(55,123),(60,123),(62,135),(64,123),(65,139),(66,102),(67,102),(68,102),(69,102),(71,103)],[(56,124),(61,124),(63,124),(64,138),(65,139),(66,140),(67,103),(68,103),(69,103),(70,103)],[(56,126),(61,125),(64,125),(65,139),(66,140),(67,141),(68,104),(69,104)],[(57,127),(61,126),(64,126),(66,126),(67,141),(68,142)],[(58,128),(62,127),(65,127),(67,127)],[(59,128),(63,128),(65,128),(66,140)],[(59,130),(63,129),(65,129)],[(60,131),(63,130),(64,137)],[(60,132),(63,131)],[(61,133),(62,136)],[(61,134)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 75 data special 22 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<75,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 22≤a) (B : a≤22) (ab : a<b) (bc : b<c) (cn : c<75)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 75 a b) :
    special a b c=true∨CutOrSingle 75 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 75 data P (tree_support P M) data_size data_wf special rows 22 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof75_22
