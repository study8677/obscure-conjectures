import FastTree161
import FastReducedQuadratic

namespace A359009.FastProof161_73
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices161 FastTree161
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(148,26390),(149,26391),(150,26392),(151,26393),(152,26394),(153,26395),(154,26396),(155,26397),(156,26317),(157,26317),(159,26317),(160,26317),(161,26317)],[(149,26391),(150,26392),(151,26393),(152,26394),(153,26395),(154,26396),(155,26397),(156,26398),(157,26318),(158,26318),(159,26318),(160,26318)],[(150,26392),(151,26393),(152,26394),(153,26395),(154,26396),(155,26397),(156,26398),(157,26399),(158,26319),(159,26319)],[(151,26393),(152,26394),(153,26395),(154,26396),(155,26397),(156,26398),(157,26399),(158,26400)],[(152,26394),(153,26395),(154,26396),(155,26397),(156,26398),(157,26399)],[(153,26395),(154,26396),(155,26397),(156,26398)],[(154,26396),(155,26397)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 161 data special 73 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<161,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 73≤a) (B : a≤73) (ab : a<b) (bc : b<c) (cn : c<161)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 161 a b) :
    special a b c=true∨CutOrSingle 161 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 161 data P (tree_support P M) data_size data_wf special rows 73 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof161_73
