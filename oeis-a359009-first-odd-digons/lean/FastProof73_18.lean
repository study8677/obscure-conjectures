import FastTree73
import FastReducedBool

namespace A359009.FastProof73_18
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices73 FastTree73
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(43,119),(49,117),(54,114),(56,111),(57,92),(59,92),(61,92),(63,92),(65,92),(66,92),(67,92),(68,92),(69,92),(70,92),(71,92),(72,92),(73,92)],[(43,119),(49,119),(54,115),(57,112),(58,93),(60,93),(62,93),(64,93),(66,93),(67,93),(68,93),(69,93),(70,93),(71,93),(72,93)],[(44,119),(50,119),(55,115),(57,128),(58,130),(59,94),(60,94),(62,94),(64,94),(66,94),(68,95),(69,94),(70,94),(71,94)],[(44,120),(49,120),(55,117),(58,113),(59,131),(60,95),(61,95),(63,95),(65,95),(67,95),(69,96),(70,95)],[(44,118),(48,118),(54,119),(58,114),(59,131),(60,132),(61,96),(62,96),(64,96),(66,96),(68,96),(69,96)],[(45,120),(49,119),(55,119),(59,115),(60,132),(61,133),(62,97),(63,97),(65,98),(67,96),(68,97)],[(46,121),(50,120),(56,120),(60,116),(61,133),(62,134),(63,98),(64,98),(65,98),(67,98)],[(46,120),(50,122),(55,120),(60,117),(62,117),(63,135),(64,99),(65,99),(66,99)],[(47,121),(50,121),(55,121),(60,118),(62,118),(63,135),(64,136),(65,100)],[(48,123),(51,122),(56,121),(60,119),(62,119),(63,135),(64,136)],[(48,122),(50,122),(54,123),(59,120),(62,120),(63,135)],[(49,123),(51,123),(55,124),(60,121),(62,121)],[(50,124),(52,124),(56,124),(60,122),(61,132)],[(51,0),(53,125),(57,124),(60,123)],[(52,0),(53,125),(56,126),(59,129)],[(53,0),(54,126),(57,126),(58,129)],[(54,0),(55,127),(57,128)],[(55,0),(56,128)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 73 data special 18 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<73,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 18≤a) (B : a≤18) (ab : a<b) (bc : b<c) (cn : c<73)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 73 a b) :
    special a b c=true∨CutOrSingle 73 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 73 data P (tree_support P M) data_size data_wf special rows 18 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof73_18
