import FastTree71
import FastReducedBool

namespace A359009.FastProof71_20
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices71 FastTree71
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(46,113),(52,113),(56,111),(57,127),(58,92),(59,92),(61,92),(63,92),(65,92),(66,92),(67,92),(68,92),(69,92),(70,92),(71,92)],[(47,114),(53,114),(56,112),(57,127),(58,128),(59,93),(60,93),(62,93),(64,93),(66,93),(67,93),(68,93),(69,93),(70,93)],[(48,115),(54,114),(57,113),(58,128),(59,129),(60,94),(61,94),(62,94),(64,94),(66,94),(67,94),(68,94),(69,94)],[(49,116),(55,114),(58,114),(59,129),(60,130),(61,95),(62,95),(63,95),(65,95),(67,95),(68,95)],[(50,116),(56,115),(59,115),(60,130),(61,131),(62,96),(63,96),(64,96),(65,96),(67,97)],[(51,117),(57,116),(59,128),(60,130),(61,131),(62,132),(63,97),(64,97),(65,97),(66,97)],[(52,118),(57,117),(60,117),(61,131),(62,132),(63,133),(64,98),(65,98)],[(53,119),(58,118),(60,129),(62,118),(63,133),(64,134)],[(54,119),(58,119),(61,119),(63,119)],[(55,120),(59,120),(61,120),(62,132)],[(55,122),(59,121),(61,121)],[(56,123),(60,122)],[(57,123),(59,123)],[(57,125),(58,128)],[(57,126)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 71 data special 20 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<71,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 20≤a) (B : a≤20) (ab : a<b) (bc : b<c) (cn : c<71)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 71 a b) :
    special a b c=true∨CutOrSingle 71 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 71 data P (tree_support P M) data_size data_wf special rows 20 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof71_20
