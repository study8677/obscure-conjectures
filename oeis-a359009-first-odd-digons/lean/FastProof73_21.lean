import FastTree73
import FastReducedBool

namespace A359009.FastProof73_21
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices73 FastTree73
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(49,118),(55,116),(58,115),(59,131),(60,95),(61,95),(63,95),(65,95),(67,95),(68,95),(69,95),(70,95),(71,95),(72,95),(73,95)],[(50,119),(56,116),(59,116),(60,132),(61,96),(62,96),(64,96),(66,96),(68,96),(69,96),(70,96),(71,96),(72,96)],[(51,119),(57,117),(59,130),(60,132),(61,133),(62,97),(63,97),(64,97),(66,97),(68,97),(69,97),(70,97),(71,97)],[(51,119),(57,118),(60,118),(61,133),(62,134),(63,98),(64,98),(65,98),(67,98),(69,98),(70,98)],[(52,120),(58,119),(61,119),(62,134),(63,135),(64,99),(65,99),(66,99),(67,99),(69,100)],[(53,121),(58,120),(61,120),(62,134),(63,135),(64,136),(65,100),(66,100),(67,100),(68,100)],[(54,122),(59,121),(62,121),(63,135),(64,136),(65,137),(66,101),(67,101)],[(55,123),(60,122),(62,122),(64,122),(65,137),(66,138)],[(56,124),(60,123),(63,123),(65,123)],[(57,124),(61,124),(63,124),(64,136)],[(57,126),(61,125),(63,125)],[(58,127),(61,126),(62,133)],[(59,127),(61,127)],[(59,129),(60,132)],[(59,130)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 73 data special 21 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<73,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 21≤a) (B : a≤21) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 73 data P (tree_support P M) data_size data_wf special rows 21 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof73_21
