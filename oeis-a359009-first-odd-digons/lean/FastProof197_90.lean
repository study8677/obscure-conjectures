import FastTree197
import FastReducedQuadratic

namespace A359009.FastProof197_90
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices197 FastTree197
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(182,39384),(183,39385),(184,39386),(185,39387),(186,39388),(187,39389),(188,39390),(189,39391),(190,39392),(191,39294),(192,39294),(194,39294),(196,39294),(197,39294)],[(183,39385),(184,39386),(185,39387),(186,39388),(187,39389),(188,39390),(189,39391),(190,39392),(191,39393),(192,39295),(193,39295),(195,39295),(196,39295)],[(184,39386),(185,39387),(186,39388),(187,39389),(188,39390),(189,39391),(190,39392),(191,39393),(192,39394),(193,39296),(194,39296),(195,39296)],[(185,39387),(186,39388),(187,39389),(188,39390),(189,39391),(190,39392),(191,39393),(192,39394),(193,39395),(194,39297)],[(186,39388),(187,39389),(188,39390),(189,39391),(190,39392),(191,39393),(192,39394),(193,39395)],[(187,39389),(188,39390),(189,39391),(190,39392),(191,39393),(192,39394)],[(188,39390),(189,39391),(190,39392),(191,39393)],[(189,39391),(190,39392)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 197 data special 90 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<197,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 90≤a) (B : a≤90) (ab : a<b) (bc : b<c) (cn : c<197)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 197 a b) :
    special a b c=true∨CutOrSingle 197 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 197 data P (tree_support P M) data_size data_wf special rows 90 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof197_90
