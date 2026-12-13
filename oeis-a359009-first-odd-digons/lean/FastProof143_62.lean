import FastTree143
import FastReducedBool

namespace A359009.FastProof143_62
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices143 FastTree143
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(126,268),(127,269),(128,270),(129,271),(130,272),(131,273),(132,274),(133,275),(134,276),(135,277),(136,206),(137,206),(138,206),(139,206),(140,206),(141,206),(142,206),(143,206)],[(127,269),(128,270),(129,271),(130,272),(131,273),(132,274),(133,275),(134,276),(135,277),(136,278),(137,207),(138,207),(139,207),(140,207),(141,207),(142,207)],[(128,270),(129,271),(130,272),(131,273),(132,274),(133,275),(134,276),(135,277),(136,278),(137,279),(138,208),(139,208),(140,208),(141,208)],[(129,271),(130,272),(131,273),(132,274),(133,275),(134,276),(135,277),(136,278),(137,279),(138,280),(139,209),(140,209)],[(130,272),(131,273),(132,274),(133,275),(134,276),(135,277),(136,278),(137,279),(138,280),(139,281)],[(131,273),(132,274),(133,275),(134,276),(135,277),(136,278),(137,279),(138,280)],[(132,274),(133,275),(134,276),(135,277),(136,278),(137,279)],[(133,275),(134,276),(135,277),(136,278)],[(134,276),(135,277)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 143 data special 62 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<143,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 62≤a) (B : a≤62) (ab : a<b) (bc : b<c) (cn : c<143)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 143 a b) :
    special a b c=true∨CutOrSingle 143 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 143 data P (tree_support P M) data_size data_wf special rows 62 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof143_62
