import FastTree71
import FastReducedBool

namespace A359009.FastProof71_18
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices71 FastTree71
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(43,115),(49,114),(53,110),(55,108),(56,90),(58,90),(60,90),(62,90),(64,90),(65,90),(66,90),(67,90),(68,90),(69,90),(70,90),(71,90)],[(43,115),(49,115),(54,111),(56,108),(57,91),(59,92),(61,90),(63,90),(65,91),(66,91),(67,91),(68,91),(69,91),(70,91)],[(43,114),(48,115),(54,113),(56,109),(57,127),(58,92),(59,92),(61,92),(63,92),(65,92),(66,92),(67,92),(68,92),(69,92)],[(44,115),(49,115),(54,113),(57,110),(58,128),(59,93),(60,93),(62,93),(64,93),(66,93),(67,93),(68,93)],[(45,118),(50,116),(56,114),(58,111),(59,129),(60,94),(61,94),(63,95),(65,93),(67,93)],[(45,116),(50,117),(56,115),(58,112),(59,129),(60,130),(61,95),(62,95),(63,95),(65,95),(66,95)],[(46,117),(51,118),(57,115),(59,113),(60,130),(61,131),(62,96),(63,96),(64,96),(65,96)],[(47,118),(51,118),(57,116),(60,114),(61,131),(62,132),(63,97),(64,97)],[(47,117),(51,119),(57,117),(60,115),(61,131),(62,132),(63,133)],[(48,118),(52,119),(57,117),(60,116),(62,116)],[(49,119),(53,120),(58,118),(61,117)],[(50,120),(54,120),(59,118),(60,129)],[(51,121),(55,121),(59,119)],[(52,122),(56,121),(58,120)],[(52,122),(55,123),(57,126)],[(53,123),(56,123)],[(54,124),(55,125)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 71 data special 18 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<71,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 18≤a) (B : a≤18) (ab : a<b) (bc : b<c) (cn : c<71)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 71 a b) :
    special a b c=true∨CutOrSingle 71 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 71 data P (tree_support P M) data_size data_wf special rows 18 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof71_18
