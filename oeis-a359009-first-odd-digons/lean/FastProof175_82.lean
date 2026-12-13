import FastTree175
import FastReducedQuadratic

namespace A359009.FastProof175_82
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices175 FastTree175
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(166,31140),(167,31141),(168,31142),(169,31143),(170,31144),(171,31145),(172,31058),(173,31058),(174,31058),(175,31058)],[(167,31141),(168,31142),(169,31143),(170,31144),(171,31145),(172,31146),(173,31059),(174,31059)],[(168,31142),(169,31143),(170,31144),(171,31145),(172,31146),(173,31147)],[(169,31143),(170,31144),(171,31145),(172,31146)],[(170,31144),(171,31145)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 175 data special 82 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<175,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 82≤a) (B : a≤82) (ab : a<b) (bc : b<c) (cn : c<175)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 175 a b) :
    special a b c=true∨CutOrSingle 175 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 175 data P (tree_support P M) data_size data_wf special rows 82 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof175_82
