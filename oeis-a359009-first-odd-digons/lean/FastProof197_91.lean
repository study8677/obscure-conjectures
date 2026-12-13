import FastTree197
import FastReducedQuadratic

namespace A359009.FastProof197_91
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices197 FastTree197
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(184,39386),(185,39387),(186,39388),(187,39389),(188,39390),(189,39391),(190,39392),(191,39393),(192,39295),(193,39295),(195,39295),(196,39295),(197,39295)],[(185,39387),(186,39388),(187,39389),(188,39390),(189,39391),(190,39392),(191,39393),(192,39394),(193,39296),(194,39296),(195,39296),(196,39296)],[(186,39388),(187,39389),(188,39390),(189,39391),(190,39392),(191,39393),(192,39394),(193,39395),(194,39297),(195,39297)],[(187,39389),(188,39390),(189,39391),(190,39392),(191,39393),(192,39394),(193,39395),(194,39396)],[(188,39390),(189,39391),(190,39392),(191,39393),(192,39394),(193,39395)],[(189,39391),(190,39392),(191,39393),(192,39394)],[(190,39392),(191,39393)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 197 data special 91 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<197,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 91≤a) (B : a≤91) (ab : a<b) (bc : b<c) (cn : c<197)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 197 a b) :
    special a b c=true∨CutOrSingle 197 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 197 data P (tree_support P M) data_size data_wf special rows 91 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof197_91
