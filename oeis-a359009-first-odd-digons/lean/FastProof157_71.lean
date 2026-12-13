import FastTree157
import FastReducedQuadratic

namespace A359009.FastProof157_71
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices157 FastTree157
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(144,25106),(145,25107),(146,25108),(147,25109),(148,25110),(149,25111),(150,25112),(151,25113),(152,25035),(153,25035),(155,25035),(156,25035),(157,25035)],[(145,25107),(146,25108),(147,25109),(148,25110),(149,25111),(150,25112),(151,25113),(152,25114),(153,25036),(154,25036),(155,25036),(156,25036)],[(146,25108),(147,25109),(148,25110),(149,25111),(150,25112),(151,25113),(152,25114),(153,25115),(154,25037),(155,25037)],[(147,25109),(148,25110),(149,25111),(150,25112),(151,25113),(152,25114),(153,25115),(154,25116)],[(148,25110),(149,25111),(150,25112),(151,25113),(152,25114),(153,25115)],[(149,25111),(150,25112),(151,25113),(152,25114)],[(150,25112),(151,25113)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 157 data special 71 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<157,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 71≤a) (B : a≤71) (ab : a<b) (bc : b<c) (cn : c<157)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 157 a b) :
    special a b c=true∨CutOrSingle 157 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 157 data P (tree_support P M) data_size data_wf special rows 71 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof157_71
