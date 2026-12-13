import FastTree201
import FastReducedQuadratic

namespace A359009.FastProof201_92
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices201 FastTree201
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(186,40988),(187,40989),(188,40990),(189,40991),(190,40992),(191,40993),(192,40994),(193,40995),(194,40996),(195,40896),(196,40896),(198,40896),(200,40896),(201,40896)],[(187,40989),(188,40990),(189,40991),(190,40992),(191,40993),(192,40994),(193,40995),(194,40996),(195,40997),(196,40897),(197,40897),(199,40897),(200,40897)],[(188,40990),(189,40991),(190,40992),(191,40993),(192,40994),(193,40995),(194,40996),(195,40997),(196,40998),(197,40898),(198,40898),(199,40898)],[(189,40991),(190,40992),(191,40993),(192,40994),(193,40995),(194,40996),(195,40997),(196,40998),(197,40999),(198,40899)],[(190,40992),(191,40993),(192,40994),(193,40995),(194,40996),(195,40997),(196,40998),(197,40999)],[(191,40993),(192,40994),(193,40995),(194,40996),(195,40997),(196,40998)],[(192,40994),(193,40995),(194,40996),(195,40997)],[(193,40995),(194,40996)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 201 data special 92 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<201,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 92≤a) (B : a≤92) (ab : a<b) (bc : b<c) (cn : c<201)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 201 a b) :
    special a b c=true∨CutOrSingle 201 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 201 data P (tree_support P M) data_size data_wf special rows 92 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof201_92
