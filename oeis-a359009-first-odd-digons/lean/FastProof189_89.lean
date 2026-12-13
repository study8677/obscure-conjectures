import FastTree189
import FastReducedQuadratic

namespace A359009.FastProof189_89
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices189 FastTree189
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(180,36278),(181,36279),(182,36280),(183,36281),(184,36282),(185,36283),(186,36189),(187,36189),(188,36189),(189,36189)],[(181,36279),(182,36280),(183,36281),(184,36282),(185,36283),(186,36284),(187,36190),(188,36190)],[(182,36280),(183,36281),(184,36282),(185,36283),(186,36284),(187,36285)],[(183,36281),(184,36282),(185,36283),(186,36284)],[(184,36282),(185,36283)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 189 data special 89 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<189,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 89≤a) (B : a≤89) (ab : a<b) (bc : b<c) (cn : c<189)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 189 a b) :
    special a b c=true∨CutOrSingle 189 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 189 data P (tree_support P M) data_size data_wf special rows 89 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof189_89
