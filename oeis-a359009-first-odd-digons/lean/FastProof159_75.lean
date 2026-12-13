import FastTree159
import FastReducedQuadratic

namespace A359009.FastProof159_75
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices159 FastTree159
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(152,25750),(153,25751),(154,25752),(155,25753),(156,25754),(157,25675),(158,25675),(159,25675)],[(153,25751),(154,25752),(155,25753),(156,25754),(157,25755),(158,25676)],[(154,25752),(155,25753),(156,25754),(157,25755)],[(155,25753),(156,25754)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 159 data special 75 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<159,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 75≤a) (B : a≤75) (ab : a<b) (bc : b<c) (cn : c<159)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 159 a b) :
    special a b c=true∨CutOrSingle 159 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 159 data P (tree_support P M) data_size data_wf special rows 75 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof159_75
