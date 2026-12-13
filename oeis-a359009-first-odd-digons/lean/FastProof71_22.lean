import FastTree71
import FastReducedBool

namespace A359009.FastProof71_22
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices71 FastTree71
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(51,116),(56,115),(58,115),(59,129),(60,94),(61,94),(62,94),(64,94),(66,94),(67,94),(68,94),(69,94),(70,94),(71,94)],[(52,116),(57,116),(59,116),(60,130),(61,95),(62,95),(63,95),(65,96),(67,96),(68,95),(69,95),(70,95)],[(52,118),(57,117),(59,117),(60,130),(61,131),(62,96),(63,96),(64,96),(65,96),(67,97),(68,96),(69,96)],[(53,119),(57,118),(59,118),(60,130),(61,131),(62,132),(63,97),(64,97),(65,97),(66,97),(67,97),(68,97)],[(54,120),(58,119),(60,119),(61,131),(62,132),(63,133),(64,98),(65,98),(66,98),(67,98)],[(55,121),(59,120),(61,120),(62,132),(63,133),(64,134),(65,99),(66,99)],[(56,121),(59,121),(61,121),(62,132),(63,133),(64,134),(65,135)],[(56,123),(59,122),(61,122),(63,122),(64,134)],[(57,123),(60,123),(62,123),(63,133)],[(57,125),(60,124),(62,124)],[(58,126),(61,125)],[(59,126),(60,129)],[(59,128)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 71 data special 22 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<71,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 22≤a) (B : a≤22) (ab : a<b) (bc : b<c) (cn : c<71)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 71 a b) :
    special a b c=true∨CutOrSingle 71 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 71 data P (tree_support P M) data_size data_wf special rows 22 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof71_22
