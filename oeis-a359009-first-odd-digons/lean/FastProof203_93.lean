import FastTree203
import FastReducedQuadratic

namespace A359009.FastProof203_93
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices203 FastTree203
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(188,41802),(189,41803),(190,41804),(191,41805),(192,41806),(193,41807),(194,41808),(195,41809),(196,41810),(197,41709),(198,41709),(200,41709),(202,41709),(203,41709)],[(189,41803),(190,41804),(191,41805),(192,41806),(193,41807),(194,41808),(195,41809),(196,41810),(197,41811),(198,41710),(199,41710),(201,41710),(202,41710)],[(190,41804),(191,41805),(192,41806),(193,41807),(194,41808),(195,41809),(196,41810),(197,41811),(198,41812),(199,41711),(200,41711),(201,41711)],[(191,41805),(192,41806),(193,41807),(194,41808),(195,41809),(196,41810),(197,41811),(198,41812),(199,41813),(200,41712)],[(192,41806),(193,41807),(194,41808),(195,41809),(196,41810),(197,41811),(198,41812),(199,41813)],[(193,41807),(194,41808),(195,41809),(196,41810),(197,41811),(198,41812)],[(194,41808),(195,41809),(196,41810),(197,41811)],[(195,41809),(196,41810)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 203 data special 93 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<203,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 93≤a) (B : a≤93) (ab : a<b) (bc : b<c) (cn : c<203)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 203 a b) :
    special a b c=true∨CutOrSingle 203 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 203 data P (tree_support P M) data_size data_wf special rows 93 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof203_93
