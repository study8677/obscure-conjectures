import FastTree73
import FastReducedBool

namespace A359009.FastProof73_20
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices73 FastTree73
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(47,118),(53,117),(57,113),(58,130),(59,94),(60,94),(62,94),(64,94),(66,94),(68,95),(69,94),(70,94),(71,94),(72,94),(73,94)],[(47,117),(53,117),(58,114),(59,131),(60,95),(61,95),(63,95),(65,95),(67,95),(68,95),(69,95),(70,95),(71,95),(72,95)],[(48,118),(54,118),(58,115),(59,131),(60,132),(61,96),(62,96),(64,96),(66,96),(68,96),(69,96),(70,96),(71,96)],[(49,119),(55,118),(59,116),(60,132),(61,133),(62,97),(63,97),(64,97),(66,97),(68,97),(70,98)],[(50,121),(56,118),(59,117),(61,117),(62,134),(63,98),(64,98),(65,98),(67,98),(69,98)],[(50,119),(56,119),(60,118),(62,118),(63,135),(64,99),(65,99),(66,99),(68,100)],[(52,121),(58,119),(61,119),(62,134),(63,135),(64,136),(65,100),(66,100),(67,100)],[(52,121),(58,120),(61,120),(63,120),(64,136),(65,137),(66,101)],[(53,122),(59,121),(62,121),(64,121),(65,137)],[(54,123),(59,122),(62,122),(64,122)],[(56,123),(60,123),(63,123)],[(56,125),(60,124),(62,124)],[(57,126),(61,125)],[(58,126),(60,126)],[(58,128),(59,131)],[(58,129)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 73 data special 20 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<73,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 20≤a) (B : a≤20) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 73 data P (tree_support P M) data_size data_wf special rows 20 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof73_20
