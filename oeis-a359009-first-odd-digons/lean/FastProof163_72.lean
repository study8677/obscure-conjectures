import FastTree163
import FastReducedQuadratic

namespace A359009.FastProof163_72
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices163 FastTree163
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(146,27040),(147,27041),(148,27042),(149,27043),(150,27044),(151,27045),(152,27046),(153,27047),(154,27048),(155,27049),(156,26968),(157,26968),(159,26968),(161,26968),(163,26969)],[(147,27041),(148,27042),(149,27043),(150,27044),(151,27045),(152,27046),(153,27047),(154,27048),(155,27049),(156,27050),(157,26969),(158,26969),(160,26968),(162,26968)],[(148,27042),(149,27043),(150,27044),(151,27045),(152,27046),(153,27047),(154,27048),(155,27049),(156,27050),(157,27051),(158,26970),(159,26970),(161,26970)],[(149,27043),(150,27044),(151,27045),(152,27046),(153,27047),(154,27048),(155,27049),(156,27050),(157,27051),(158,27052),(159,26971),(160,26971)],[(150,27044),(151,27045),(152,27046),(153,27047),(154,27048),(155,27049),(156,27050),(157,27051),(158,27052),(159,27053)],[(151,27045),(152,27046),(153,27047),(154,27048),(155,27049),(156,27050),(157,27051),(158,27052)],[(152,27046),(153,27047),(154,27048),(155,27049),(156,27050),(157,27051)],[(153,27047),(154,27048),(155,27049),(156,27050)],[(154,27048),(155,27049)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 163 data special 72 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<163,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 72≤a) (B : a≤72) (ab : a<b) (bc : b<c) (cn : c<163)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 163 a b) :
    special a b c=true∨CutOrSingle 163 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 163 data P (tree_support P M) data_size data_wf special rows 72 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof163_72
