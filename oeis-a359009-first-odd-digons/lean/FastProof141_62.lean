import FastTree141
import FastReducedBool

namespace A359009.FastProof141_62
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices141 FastTree141
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(126,266),(127,267),(128,268),(129,269),(130,270),(131,271),(132,272),(133,273),(134,274),(135,204),(136,204),(137,204),(138,204),(139,204),(140,204),(141,204)],[(127,267),(128,268),(129,269),(130,270),(131,271),(132,272),(133,273),(134,274),(135,275),(136,205),(137,205),(138,205),(139,205),(140,205)],[(128,268),(129,269),(130,270),(131,271),(132,272),(133,273),(134,274),(135,275),(136,276),(137,206),(138,206),(139,206)],[(129,269),(130,270),(131,271),(132,272),(133,273),(134,274),(135,275),(136,276),(137,277),(138,207)],[(130,270),(131,271),(132,272),(133,273),(134,274),(135,275),(136,276),(137,277)],[(131,271),(132,272),(133,273),(134,274),(135,275),(136,276)],[(132,272),(133,273),(134,274),(135,275)],[(133,273),(134,274)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 141 data special 62 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<141,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 62≤a) (B : a≤62) (ab : a<b) (bc : b<c) (cn : c<141)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 141 a b) :
    special a b c=true∨CutOrSingle 141 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 141 data P (tree_support P M) data_size data_wf special rows 62 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof141_62
