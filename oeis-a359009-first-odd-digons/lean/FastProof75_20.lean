import FastTree75
import FastReducedBool

namespace A359009.FastProof75_20
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices75 FastTree75
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(47,121),(53,120),(58,116),(59,133),(60,96),(62,97),(64,96),(66,96),(68,96),(69,96),(70,96),(71,96),(72,96),(73,96),(74,96),(75,96)],[(48,122),(54,120),(59,117),(60,134),(61,97),(62,97),(64,97),(66,97),(68,97),(70,97),(71,97),(72,97),(73,97),(74,97)],[(48,121),(54,121),(59,117),(60,134),(61,135),(62,98),(63,98),(65,98),(67,98),(69,98),(71,99),(72,98),(73,98)],[(49,122),(55,121),(60,118),(61,135),(62,136),(63,99),(64,99),(66,99),(68,99),(70,99),(72,100)],[(49,122),(55,122),(60,119),(62,119),(63,137),(64,100),(65,100),(66,100),(68,100),(70,100),(71,100)],[(50,123),(56,123),(61,120),(63,120),(64,138),(65,101),(66,101),(67,101),(69,101),(70,101)],[(51,123),(57,123),(61,121),(63,121),(64,138),(65,139),(66,102),(67,102),(68,102),(69,102)],[(52,124),(58,123),(62,122),(64,122),(65,139),(66,140),(67,103),(68,103)],[(53,125),(59,124),(63,123),(65,123),(66,140),(67,141)],[(54,126),(60,124),(63,124),(65,124),(66,140)],[(55,126),(60,125),(63,125),(65,125)],[(56,127),(61,126),(64,126)],[(57,128),(61,127),(63,127)],[(58,128),(62,128)],[(59,129),(61,133)],[(59,131),(60,134)],[(59,132)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 75 data special 20 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<75,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 20≤a) (B : a≤20) (ab : a<b) (bc : b<c) (cn : c<75)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 75 a b) :
    special a b c=true∨CutOrSingle 75 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 75 data P (tree_support P M) data_size data_wf special rows 20 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof75_20
