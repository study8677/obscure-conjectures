import FastTree159
import FastReducedQuadratic

namespace A359009.FastProof159_72
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices159 FastTree159
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(146,25744),(147,25745),(148,25746),(149,25747),(150,25748),(151,25749),(152,25750),(153,25751),(154,25672),(155,25672),(157,25672),(158,25672),(159,25672)],[(147,25745),(148,25746),(149,25747),(150,25748),(151,25749),(152,25750),(153,25751),(154,25752),(155,25673),(156,25673),(157,25673),(158,25673)],[(148,25746),(149,25747),(150,25748),(151,25749),(152,25750),(153,25751),(154,25752),(155,25753),(156,25674),(157,25674)],[(149,25747),(150,25748),(151,25749),(152,25750),(153,25751),(154,25752),(155,25753),(156,25754)],[(150,25748),(151,25749),(152,25750),(153,25751),(154,25752),(155,25753)],[(151,25749),(152,25750),(153,25751),(154,25752)],[(152,25750),(153,25751)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 159 data special 72 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<159,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 72≤a) (B : a≤72) (ab : a<b) (bc : b<c) (cn : c<159)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 159 a b) :
    special a b c=true∨CutOrSingle 159 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 159 data P (tree_support P M) data_size data_wf special rows 72 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof159_72
