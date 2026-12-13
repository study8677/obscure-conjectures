import FastTree195
import FastReducedBool

namespace A359009.FastProof195_89
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices195 FastTree195
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(180,374),(181,375),(182,376),(183,377),(184,378),(185,379),(186,380),(187,381),(188,382),(189,285),(190,285),(191,285),(192,285),(193,285),(194,285),(195,285)],[(181,375),(182,376),(183,377),(184,378),(185,379),(186,380),(187,381),(188,382),(189,383),(190,286),(191,286),(192,286),(193,286),(194,286)],[(182,376),(183,377),(184,378),(185,379),(186,380),(187,381),(188,382),(189,383),(190,384),(191,287),(192,287),(193,287)],[(183,377),(184,378),(185,379),(186,380),(187,381),(188,382),(189,383),(190,384),(191,385),(192,288)],[(184,378),(185,379),(186,380),(187,381),(188,382),(189,383),(190,384),(191,385)],[(185,379),(186,380),(187,381),(188,382),(189,383),(190,384)],[(186,380),(187,381),(188,382),(189,383)],[(187,381),(188,382)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 195 data special 89 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<195,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 89≤a) (B : a≤89) (ab : a<b) (bc : b<c) (cn : c<195)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 195 a b) :
    special a b c=true∨CutOrSingle 195 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 195 data P (tree_support P M) data_size data_wf special rows 89 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof195_89
