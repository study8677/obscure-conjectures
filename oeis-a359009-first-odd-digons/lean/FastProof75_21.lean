import FastTree75
import FastReducedBool

namespace A359009.FastProof75_21
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices75 FastTree75
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(49,122),(55,119),(59,117),(60,134),(61,97),(62,97),(64,97),(66,97),(68,97),(70,98),(71,97),(72,97),(73,97),(74,97),(75,97)],[(50,122),(56,119),(60,118),(61,135),(62,98),(63,98),(65,98),(67,98),(69,98),(71,99),(72,98),(73,98),(74,98)],[(50,121),(56,120),(60,119),(61,135),(62,136),(63,99),(64,99),(66,100),(68,98),(70,98),(71,99),(72,99),(73,99)],[(51,122),(57,120),(61,120),(62,136),(63,137),(64,100),(65,100),(66,100),(68,100),(70,100),(72,101)],[(52,122),(58,121),(61,121),(63,121),(64,138),(65,101),(66,101),(67,101),(69,101),(71,101)],[(53,123),(59,122),(62,122),(64,122),(65,139),(66,102),(67,102),(68,102),(70,103)],[(54,124),(60,123),(63,123),(64,138),(65,139),(66,140),(67,103),(68,103),(69,103)],[(55,125),(60,124),(63,124),(65,124),(66,140),(67,141),(68,104)],[(56,126),(61,125),(64,125),(66,125),(67,141)],[(57,126),(62,126),(65,126),(66,140)],[(58,127),(62,127),(65,127)],[(59,128),(63,128),(64,138)],[(59,130),(63,129)],[(60,130),(62,130)],[(60,132),(61,135)],[(60,133)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 75 data special 21 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<75,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 21≤a) (B : a≤21) (ab : a<b) (bc : b<c) (cn : c<75)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 75 a b) :
    special a b c=true∨CutOrSingle 75 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 75 data P (tree_support P M) data_size data_wf special rows 21 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof75_21
