import FastTree189
import FastReducedQuadratic

namespace A359009.FastProof189_86
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices189 FastTree189
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(174,36272),(175,36273),(176,36274),(177,36275),(178,36276),(179,36277),(180,36278),(181,36279),(182,36280),(183,36186),(184,36186),(186,36186),(188,36186),(189,36186)],[(175,36273),(176,36274),(177,36275),(178,36276),(179,36277),(180,36278),(181,36279),(182,36280),(183,36281),(184,36187),(185,36187),(187,36187),(188,36187)],[(176,36274),(177,36275),(178,36276),(179,36277),(180,36278),(181,36279),(182,36280),(183,36281),(184,36282),(185,36188),(186,36188),(187,36188)],[(177,36275),(178,36276),(179,36277),(180,36278),(181,36279),(182,36280),(183,36281),(184,36282),(185,36283),(186,36189)],[(178,36276),(179,36277),(180,36278),(181,36279),(182,36280),(183,36281),(184,36282),(185,36283)],[(179,36277),(180,36278),(181,36279),(182,36280),(183,36281),(184,36282)],[(180,36278),(181,36279),(182,36280),(183,36281)],[(181,36279),(182,36280)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 189 data special 86 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<189,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 86≤a) (B : a≤86) (ab : a<b) (bc : b<c) (cn : c<189)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 189 a b) :
    special a b c=true∨CutOrSingle 189 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 189 data P (tree_support P M) data_size data_wf special rows 86 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof189_86
