import FastTree73
import FastReducedBool

namespace A359009.FastProof73_19
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices73 FastTree73
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(45,118),(51,117),(56,114),(57,129),(58,93),(60,93),(62,93),(64,93),(66,93),(67,93),(68,93),(69,93),(70,93),(71,93),(72,93),(73,93)],[(45,118),(51,118),(56,114),(58,112),(59,94),(60,94),(62,94),(64,94),(66,94),(68,95),(69,94),(70,94),(71,94),(72,94)],[(46,120),(52,118),(57,114),(58,130),(59,131),(60,95),(61,95),(63,95),(65,95),(67,95),(69,96),(70,95),(71,95)],[(47,120),(53,119),(58,115),(59,131),(60,132),(61,96),(62,96),(64,96),(66,96),(68,96),(70,97)],[(47,119),(52,119),(58,117),(60,115),(61,133),(62,97),(63,97),(65,98),(67,96),(69,96)],[(48,120),(53,119),(58,116),(60,116),(61,133),(62,134),(63,98),(64,98),(65,98),(67,98),(68,98)],[(49,121),(54,120),(59,117),(61,117),(62,134),(63,135),(64,99),(65,99),(66,99),(67,99)],[(49,120),(54,121),(59,118),(61,118),(63,118),(64,136),(65,100),(66,100)],[(50,121),(55,121),(60,119),(62,119),(63,135),(64,136),(65,137)],[(51,122),(56,122),(60,120),(63,120),(64,136)],[(52,123),(57,122),(61,121),(63,121)],[(53,124),(58,122),(62,122)],[(54,124),(59,123),(61,132)],[(55,125),(59,124),(60,131)],[(56,126),(59,129)],[(57,126),(58,129)],[(57,128)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 73 data special 19 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<73,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 19≤a) (B : a≤19) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 73 data P (tree_support P M) data_size data_wf special rows 19 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof73_19
