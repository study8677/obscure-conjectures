import FastTree75
import FastReducedBool

namespace A359009.FastProof75_19
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices75 FastTree75
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(45,121),(51,120),(56,117),(58,114),(59,95),(61,95),(63,95),(65,95),(67,95),(69,96),(70,95),(71,95),(72,95),(73,95),(74,95),(75,95)],[(45,121),(51,121),(56,118),(59,115),(60,96),(62,97),(64,95),(66,95),(68,95),(69,96),(70,96),(71,96),(72,96),(73,96),(74,96)],[(46,123),(51,120),(57,119),(59,115),(60,134),(61,97),(62,97),(64,97),(66,97),(68,97),(70,97),(71,97),(72,97),(73,97)],[(47,123),(52,121),(58,119),(60,116),(61,135),(62,98),(63,98),(65,98),(67,98),(69,98),(71,98),(72,98)],[(47,124),(52,122),(58,120),(61,117),(62,136),(63,99),(64,99),(66,99),(68,99),(70,99),(71,99)],[(47,122),(52,123),(58,121),(61,118),(62,136),(63,137),(64,100),(65,100),(67,101),(69,99),(70,100)],[(48,123),(53,124),(59,121),(62,119),(63,137),(64,138),(65,101),(66,101),(67,101),(69,101)],[(49,124),(54,125),(60,122),(63,120),(64,138),(65,139),(66,102),(67,102),(68,102)],[(50,125),(55,125),(60,121),(63,121),(65,121),(66,140),(67,103)],[(50,124),(54,126),(60,124),(63,122),(65,122),(66,140)],[(51,125),(55,126),(60,124),(63,123),(65,123)],[(52,126),(56,127),(61,124),(64,124)],[(53,127),(57,127),(62,125),(63,136)],[(54,128),(58,128),(62,126)],[(55,129),(59,128),(61,127)],[(55,129),(58,130),(60,133)],[(56,130),(59,130)],[(57,131),(58,132)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 75 data special 19 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<75,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 19≤a) (B : a≤19) (ab : a<b) (bc : b<c) (cn : c<75)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 75 a b) :
    special a b c=true∨CutOrSingle 75 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 75 data P (tree_support P M) data_size data_wf special rows 19 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof75_19
