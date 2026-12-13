import FastTree141
import FastReducedBool

namespace A359009.FastProof141_64
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices141 FastTree141
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(130,270),(131,271),(132,272),(133,273),(134,274),(135,275),(136,276),(137,206),(138,206),(139,206),(140,206),(141,206)],[(131,271),(132,272),(133,273),(134,274),(135,275),(136,276),(137,277),(138,207),(139,207),(140,207)],[(132,272),(133,273),(134,274),(135,275),(136,276),(137,277),(138,278),(139,208)],[(133,273),(134,274),(135,275),(136,276),(137,277),(138,278)],[(134,274),(135,275),(136,276),(137,277)],[(135,275),(136,276)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 141 data special 64 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<141,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 64≤a) (B : a≤64) (ab : a<b) (bc : b<c) (cn : c<141)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 141 a b) :
    special a b c=true∨CutOrSingle 141 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 141 data P (tree_support P M) data_size data_wf special rows 64 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof141_64
