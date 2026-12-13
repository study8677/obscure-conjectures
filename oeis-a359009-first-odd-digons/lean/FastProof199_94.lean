import FastTree199
import FastReducedQuadratic

namespace A359009.FastProof199_94
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices199 FastTree199
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(190,40188),(191,40189),(192,40190),(193,40191),(194,40192),(195,40193),(196,40094),(197,40094),(198,40094),(199,40094)],[(191,40189),(192,40190),(193,40191),(194,40192),(195,40193),(196,40194),(197,40095),(198,40095)],[(192,40190),(193,40191),(194,40192),(195,40193),(196,40194),(197,40195)],[(193,40191),(194,40192),(195,40193),(196,40194)],[(194,40192),(195,40193)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 199 data special 94 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<199,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 94≤a) (B : a≤94) (ab : a<b) (bc : b<c) (cn : c<199)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 199 a b) :
    special a b c=true∨CutOrSingle 199 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 199 data P (tree_support P M) data_size data_wf special rows 94 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof199_94
