import FastTree199
import FastReducedQuadratic

namespace A359009.FastProof199_92
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices199 FastTree199
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(186,40184),(187,40185),(188,40186),(189,40187),(190,40188),(191,40189),(192,40190),(193,40191),(194,40092),(195,40092),(197,40092),(198,40092),(199,40092)],[(187,40185),(188,40186),(189,40187),(190,40188),(191,40189),(192,40190),(193,40191),(194,40192),(195,40093),(196,40093),(197,40093),(198,40093)],[(188,40186),(189,40187),(190,40188),(191,40189),(192,40190),(193,40191),(194,40192),(195,40193),(196,40094),(197,40094)],[(189,40187),(190,40188),(191,40189),(192,40190),(193,40191),(194,40192),(195,40193),(196,40194)],[(190,40188),(191,40189),(192,40190),(193,40191),(194,40192),(195,40193)],[(191,40189),(192,40190),(193,40191),(194,40192)],[(192,40190),(193,40191)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 199 data special 92 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<199,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 92≤a) (B : a≤92) (ab : a<b) (bc : b<c) (cn : c<199)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 199 a b) :
    special a b c=true∨CutOrSingle 199 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 199 data P (tree_support P M) data_size data_wf special rows 92 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof199_92
