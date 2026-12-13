import FastTree161
import FastReducedQuadratic

namespace A359009.FastProof161_71
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices161 FastTree161
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(144,26386),(145,26387),(146,26388),(147,26389),(148,26390),(149,26391),(150,26392),(151,26393),(152,26394),(153,26395),(154,26315),(155,26315),(157,26315),(159,26315),(161,26316)],[(145,26387),(146,26388),(147,26389),(148,26390),(149,26391),(150,26392),(151,26393),(152,26394),(153,26395),(154,26396),(155,26316),(156,26316),(158,26315),(160,26315)],[(146,26388),(147,26389),(148,26390),(149,26391),(150,26392),(151,26393),(152,26394),(153,26395),(154,26396),(155,26397),(156,26317),(157,26317),(159,26317)],[(147,26389),(148,26390),(149,26391),(150,26392),(151,26393),(152,26394),(153,26395),(154,26396),(155,26397),(156,26398),(157,26318),(158,26318)],[(148,26390),(149,26391),(150,26392),(151,26393),(152,26394),(153,26395),(154,26396),(155,26397),(156,26398),(157,26399)],[(149,26391),(150,26392),(151,26393),(152,26394),(153,26395),(154,26396),(155,26397),(156,26398)],[(150,26392),(151,26393),(152,26394),(153,26395),(154,26396),(155,26397)],[(151,26393),(152,26394),(153,26395),(154,26396)],[(152,26394),(153,26395)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 161 data special 71 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<161,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 71≤a) (B : a≤71) (ab : a<b) (bc : b<c) (cn : c<161)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 161 a b) :
    special a b c=true∨CutOrSingle 161 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 161 data P (tree_support P M) data_size data_wf special rows 71 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof161_71
