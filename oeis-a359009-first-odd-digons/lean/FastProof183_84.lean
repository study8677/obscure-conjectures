import FastTree183
import FastReducedQuadratic

namespace A359009.FastProof183_84
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices183 FastTree183
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(170,34024),(171,34025),(172,34026),(173,34027),(174,34028),(175,34029),(176,34030),(177,34031),(178,33940),(179,33940),(181,33940),(182,33940),(183,33940)],[(171,34025),(172,34026),(173,34027),(174,34028),(175,34029),(176,34030),(177,34031),(178,34032),(179,33941),(180,33941),(181,33941),(182,33941)],[(172,34026),(173,34027),(174,34028),(175,34029),(176,34030),(177,34031),(178,34032),(179,34033),(180,33942),(181,33942)],[(173,34027),(174,34028),(175,34029),(176,34030),(177,34031),(178,34032),(179,34033),(180,34034)],[(174,34028),(175,34029),(176,34030),(177,34031),(178,34032),(179,34033)],[(175,34029),(176,34030),(177,34031),(178,34032)],[(176,34030),(177,34031)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 183 data special 84 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<183,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 84≤a) (B : a≤84) (ab : a<b) (bc : b<c) (cn : c<183)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 183 a b) :
    special a b c=true∨CutOrSingle 183 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 183 data P (tree_support P M) data_size data_wf special rows 84 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof183_84
