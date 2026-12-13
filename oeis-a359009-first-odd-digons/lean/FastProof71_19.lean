import FastTree71
import FastReducedBool

namespace A359009.FastProof71_19
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices71 FastTree71
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(45,115),(51,114),(55,109),(56,126),(57,91),(59,92),(61,91),(63,91),(65,91),(66,91),(67,91),(68,91),(69,91),(70,91),(71,91)],[(45,114),(51,114),(56,111),(57,127),(58,92),(59,92),(61,92),(63,92),(65,92),(66,92),(67,92),(68,92),(69,92),(70,92)],[(46,116),(52,115),(56,111),(57,127),(58,128),(59,93),(60,93),(62,93),(64,93),(66,93),(67,93),(68,93),(69,93)],[(47,117),(53,115),(57,112),(58,128),(59,129),(60,94),(61,94),(63,95),(65,93),(67,94),(68,94)],[(47,116),(53,116),(57,113),(59,113),(60,130),(61,95),(62,95),(63,95),(65,95),(67,95)],[(48,117),(54,116),(58,114),(60,114),(61,131),(62,96),(63,96),(64,96),(66,97)],[(49,117),(55,117),(59,115),(61,115),(62,132),(63,97),(64,97),(65,97)],[(50,118),(56,117),(59,116),(61,116),(62,132),(63,133),(64,98)],[(51,119),(57,117),(60,117),(62,117),(63,133)],[(52,120),(57,118),(60,118),(62,118)],[(53,120),(58,119),(61,119)],[(54,121),(58,120),(60,120)],[(55,121),(59,121)],[(56,122),(58,126)],[(56,124),(57,127)],[(56,125)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 71 data special 19 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<71,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 19≤a) (B : a≤19) (ab : a<b) (bc : b<c) (cn : c<71)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 71 a b) :
    special a b c=true∨CutOrSingle 71 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 71 data P (tree_support P M) data_size data_wf special rows 19 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof71_19
