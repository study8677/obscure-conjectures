import FastTree165
import FastReducedFactored

namespace A359009.FastProof165_74
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices165 FastTree165
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(150,314),(151,315),(152,316),(153,317),(154,318),(155,319),(156,320),(157,321),(158,322),(159,240),(160,240),(161,240),(162,240),(163,240),(164,240),(165,240)],[(151,315),(152,316),(153,317),(154,318),(155,319),(156,320),(157,321),(158,322),(159,323),(160,241),(161,241),(162,241),(163,241),(164,241)],[(152,316),(153,317),(154,318),(155,319),(156,320),(157,321),(158,322),(159,323),(160,324),(161,242),(162,242),(163,242)],[(153,317),(154,318),(155,319),(156,320),(157,321),(158,322),(159,323),(160,324),(161,325),(162,243)],[(154,318),(155,319),(156,320),(157,321),(158,322),(159,323),(160,324),(161,325)],[(155,319),(156,320),(157,321),(158,322),(159,323),(160,324)],[(156,320),(157,321),(158,322),(159,323)],[(157,321),(158,322)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 165 data special 74 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<165,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 74≤a) (B : a≤74) (ab : a<b) (bc : b<c) (cn : c<165)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 165 a b) :
    special a b c=true∨CutOrSingle 165 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 165 data P (tree_support P M) data_size data_wf special rows 74 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof165_74
