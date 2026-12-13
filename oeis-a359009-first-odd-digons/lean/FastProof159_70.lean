import FastTree159
import FastReducedQuadratic

namespace A359009.FastProof159_70
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices159 FastTree159
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(142,25740),(143,25741),(144,25742),(145,25743),(146,25744),(147,25745),(148,25746),(149,25747),(150,25748),(151,25749),(152,25670),(153,25670),(155,25670),(157,25670),(159,25671)],[(143,25741),(144,25742),(145,25743),(146,25744),(147,25745),(148,25746),(149,25747),(150,25748),(151,25749),(152,25750),(153,25671),(154,25671),(156,25670),(158,25670)],[(144,25742),(145,25743),(146,25744),(147,25745),(148,25746),(149,25747),(150,25748),(151,25749),(152,25750),(153,25751),(154,25672),(155,25672),(157,25672)],[(145,25743),(146,25744),(147,25745),(148,25746),(149,25747),(150,25748),(151,25749),(152,25750),(153,25751),(154,25752),(155,25673),(156,25673)],[(146,25744),(147,25745),(148,25746),(149,25747),(150,25748),(151,25749),(152,25750),(153,25751),(154,25752),(155,25753)],[(147,25745),(148,25746),(149,25747),(150,25748),(151,25749),(152,25750),(153,25751),(154,25752)],[(148,25746),(149,25747),(150,25748),(151,25749),(152,25750),(153,25751)],[(149,25747),(150,25748),(151,25749),(152,25750)],[(150,25748),(151,25749)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 159 data special 70 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<159,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 70≤a) (B : a≤70) (ab : a<b) (bc : b<c) (cn : c<159)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 159 a b) :
    special a b c=true∨CutOrSingle 159 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 159 data P (tree_support P M) data_size data_wf special rows 70 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof159_70
