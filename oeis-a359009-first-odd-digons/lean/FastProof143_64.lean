import FastTree143
import FastReducedBool

namespace A359009.FastProof143_64
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices143 FastTree143
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(130,272),(131,273),(132,274),(133,275),(134,276),(135,277),(136,278),(137,279),(138,208),(139,208),(140,208),(141,208),(142,208),(143,208)],[(131,273),(132,274),(133,275),(134,276),(135,277),(136,278),(137,279),(138,280),(139,209),(140,209),(141,209),(142,209)],[(132,274),(133,275),(134,276),(135,277),(136,278),(137,279),(138,280),(139,281),(140,210),(141,210)],[(133,275),(134,276),(135,277),(136,278),(137,279),(138,280),(139,281),(140,282)],[(134,276),(135,277),(136,278),(137,279),(138,280),(139,281)],[(135,277),(136,278),(137,279),(138,280)],[(136,278),(137,279)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 143 data special 64 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<143,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 64≤a) (B : a≤64) (ab : a<b) (bc : b<c) (cn : c<143)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 143 a b) :
    special a b c=true∨CutOrSingle 143 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 143 data P (tree_support P M) data_size data_wf special rows 64 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof143_64
