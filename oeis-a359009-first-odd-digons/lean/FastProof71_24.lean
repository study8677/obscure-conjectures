import FastTree71
import FastReducedBool

namespace A359009.FastProof71_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices71 FastTree71
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(54,119),(57,119),(59,119),(60,130),(61,131),(62,96),(63,96),(64,96),(65,96),(66,96),(67,96),(68,96),(69,96),(70,96),(71,96)],[(55,120),(58,120),(60,120),(61,131),(62,132),(63,97),(64,97),(65,97),(66,97),(67,97),(68,97),(69,97),(70,97)],[(55,122),(58,121),(60,121),(61,131),(62,132),(63,133),(64,98),(65,98),(66,98),(67,98),(68,98),(69,98)],[(56,123),(59,122),(61,122),(62,132),(63,133),(64,134),(65,99),(66,99),(67,99),(68,99)],[(57,123),(60,123),(62,123),(63,133),(64,134),(65,135),(66,100),(67,100)],[(57,125),(60,124),(62,124),(63,133),(64,134),(65,135),(66,136)],[(58,126),(60,129),(62,125),(63,133),(64,134),(65,135)],[(59,126),(61,126),(63,126),(64,134)],[(59,128),(61,130),(63,127)],[(60,129),(62,128)],[(61,130)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 71 data special 24 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<71,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 24≤a) (B : a≤24) (ab : a<b) (bc : b<c) (cn : c<71)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 71 a b) :
    special a b c=true∨CutOrSingle 71 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 71 data P (tree_support P M) data_size data_wf special rows 24 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof71_24
