import FastTree73
import FastReducedBool

namespace A359009.FastProof73_22
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices73 FastTree73
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(51,118),(57,117),(59,117),(60,132),(61,96),(62,96),(64,96),(66,96),(68,96),(69,96),(70,96),(71,96),(72,96),(73,96)],[(52,119),(57,118),(59,118),(60,132),(61,133),(62,97),(63,97),(64,97),(66,97),(68,97),(69,97),(70,97),(71,97),(72,97)],[(53,120),(58,119),(60,119),(61,133),(62,134),(63,98),(64,98),(65,98),(67,99),(69,98),(70,98),(71,98)],[(54,120),(59,120),(61,120),(62,134),(63,135),(64,99),(65,99),(66,99),(67,99),(69,100),(70,99)],[(54,122),(59,121),(61,121),(62,134),(63,135),(64,136),(65,100),(66,100),(67,100),(68,100),(69,100)],[(55,123),(59,122),(62,122),(63,135),(64,136),(65,137),(66,101),(67,101),(68,101)],[(56,124),(60,123),(62,123),(64,123),(65,137),(66,138),(67,102)],[(57,124),(61,124),(63,124),(65,124),(66,138)],[(58,125),(61,125),(63,125),(65,125)],[(58,127),(61,126),(63,126),(64,136)],[(59,127),(62,127),(63,135)],[(59,129),(62,128)],[(60,130),(61,133)],[(60,131)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 73 data special 22 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<73,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 22≤a) (B : a≤22) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 73 data P (tree_support P M) data_size data_wf special rows 22 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof73_22
