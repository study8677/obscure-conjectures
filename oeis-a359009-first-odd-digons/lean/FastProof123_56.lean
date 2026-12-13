import FastTree123
import FastReducedQuadratic

namespace A359009.FastProof123_56
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices123 FastTree123
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(114,15488),(115,15489),(116,15490),(117,15491),(118,15492),(119,15493),(120,15432),(121,15432),(122,15432),(123,15432)],[(115,15489),(116,15490),(117,15491),(118,15492),(119,15493),(120,15494),(121,15433),(122,15433)],[(116,15490),(117,15491),(118,15492),(119,15493),(120,15494),(121,15495)],[(117,15491),(118,15492),(119,15493),(120,15494)],[(118,15492),(119,15493)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 123 data special 56 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<123,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 56≤a) (B : a≤56) (ab : a<b) (bc : b<c) (cn : c<123)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 123 a b) :
    special a b c=true∨CutOrSingle 123 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 123 data P (tree_support P M) data_size data_wf special rows 56 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof123_56
