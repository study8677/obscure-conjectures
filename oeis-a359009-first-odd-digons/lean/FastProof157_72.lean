import FastTree157
import FastReducedQuadratic

namespace A359009.FastProof157_72
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices157 FastTree157
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(146,25108),(147,25109),(148,25110),(149,25111),(150,25112),(151,25113),(152,25114),(153,25036),(154,25036),(155,25036),(156,25036),(157,25036)],[(147,25109),(148,25110),(149,25111),(150,25112),(151,25113),(152,25114),(153,25115),(154,25037),(155,25037),(156,25037)],[(148,25110),(149,25111),(150,25112),(151,25113),(152,25114),(153,25115),(154,25116),(155,25038)],[(149,25111),(150,25112),(151,25113),(152,25114),(153,25115),(154,25116)],[(150,25112),(151,25113),(152,25114),(153,25115)],[(151,25113),(152,25114)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 157 data special 72 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<157,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 72≤a) (B : a≤72) (ab : a<b) (bc : b<c) (cn : c<157)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 157 a b) :
    special a b c=true∨CutOrSingle 157 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 157 data P (tree_support P M) data_size data_wf special rows 72 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof157_72
