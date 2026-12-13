import FastTree201
import FastReducedQuadratic

namespace A359009.FastProof201_93
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices201 FastTree201
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(188,40990),(189,40991),(190,40992),(191,40993),(192,40994),(193,40995),(194,40996),(195,40997),(196,40897),(197,40897),(199,40897),(200,40897),(201,40897)],[(189,40991),(190,40992),(191,40993),(192,40994),(193,40995),(194,40996),(195,40997),(196,40998),(197,40898),(198,40898),(199,40898),(200,40898)],[(190,40992),(191,40993),(192,40994),(193,40995),(194,40996),(195,40997),(196,40998),(197,40999),(198,40899),(199,40899)],[(191,40993),(192,40994),(193,40995),(194,40996),(195,40997),(196,40998),(197,40999),(198,41000)],[(192,40994),(193,40995),(194,40996),(195,40997),(196,40998),(197,40999)],[(193,40995),(194,40996),(195,40997),(196,40998)],[(194,40996),(195,40997)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 201 data special 93 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<201,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 93≤a) (B : a≤93) (ab : a<b) (bc : b<c) (cn : c<201)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 201 a b) :
    special a b c=true∨CutOrSingle 201 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 201 data P (tree_support P M) data_size data_wf special rows 93 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof201_93
