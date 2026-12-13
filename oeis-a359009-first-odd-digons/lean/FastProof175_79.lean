import FastTree175
import FastReducedQuadratic

namespace A359009.FastProof175_79
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices175 FastTree175
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(160,31134),(161,31135),(162,31136),(163,31137),(164,31138),(165,31139),(166,31140),(167,31141),(168,31142),(169,31055),(170,31055),(172,31055),(174,31055),(175,31055)],[(161,31135),(162,31136),(163,31137),(164,31138),(165,31139),(166,31140),(167,31141),(168,31142),(169,31143),(170,31056),(171,31056),(173,31056),(174,31056)],[(162,31136),(163,31137),(164,31138),(165,31139),(166,31140),(167,31141),(168,31142),(169,31143),(170,31144),(171,31057),(172,31057),(173,31057)],[(163,31137),(164,31138),(165,31139),(166,31140),(167,31141),(168,31142),(169,31143),(170,31144),(171,31145),(172,31058)],[(164,31138),(165,31139),(166,31140),(167,31141),(168,31142),(169,31143),(170,31144),(171,31145)],[(165,31139),(166,31140),(167,31141),(168,31142),(169,31143),(170,31144)],[(166,31140),(167,31141),(168,31142),(169,31143)],[(167,31141),(168,31142)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 175 data special 79 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<175,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 79≤a) (B : a≤79) (ab : a<b) (bc : b<c) (cn : c<175)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 175 a b) :
    special a b c=true∨CutOrSingle 175 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 175 data P (tree_support P M) data_size data_wf special rows 79 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof175_79
