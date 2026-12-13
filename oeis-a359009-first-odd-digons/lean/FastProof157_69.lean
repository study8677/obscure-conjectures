import FastTree157
import FastReducedQuadratic

namespace A359009.FastProof157_69
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices157 FastTree157
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(140,25102),(141,25103),(142,25104),(143,25105),(144,25106),(145,25107),(146,25108),(147,25109),(148,25110),(149,25111),(150,25033),(151,25033),(153,25033),(155,25033),(157,25034)],[(141,25103),(142,25104),(143,25105),(144,25106),(145,25107),(146,25108),(147,25109),(148,25110),(149,25111),(150,25112),(151,25034),(152,25034),(154,25033),(156,25033)],[(142,25104),(143,25105),(144,25106),(145,25107),(146,25108),(147,25109),(148,25110),(149,25111),(150,25112),(151,25113),(152,25035),(153,25035),(155,25035)],[(143,25105),(144,25106),(145,25107),(146,25108),(147,25109),(148,25110),(149,25111),(150,25112),(151,25113),(152,25114),(153,25036),(154,25036)],[(144,25106),(145,25107),(146,25108),(147,25109),(148,25110),(149,25111),(150,25112),(151,25113),(152,25114),(153,25115)],[(145,25107),(146,25108),(147,25109),(148,25110),(149,25111),(150,25112),(151,25113),(152,25114)],[(146,25108),(147,25109),(148,25110),(149,25111),(150,25112),(151,25113)],[(147,25109),(148,25110),(149,25111),(150,25112)],[(148,25110),(149,25111)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 157 data special 69 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<157,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 69≤a) (B : a≤69) (ab : a<b) (bc : b<c) (cn : c<157)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 157 a b) :
    special a b c=true∨CutOrSingle 157 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 157 data P (tree_support P M) data_size data_wf special rows 69 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof157_69
