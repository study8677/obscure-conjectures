import FastTree77

namespace A359009.FastProof77_30
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices77 FastTree77
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(63,138),(65,140),(66,142),(67,143),(68,144),(69,145),(70,146),(71,108),(72,108),(73,108),(74,108),(75,108),(76,108),(77,108)],[(64,139),(65,141),(66,142),(67,143),(68,144),(69,145),(70,146),(71,147),(72,109),(73,109),(74,109),(75,109),(76,109)],[(65,140),(66,142),(67,143),(68,144),(69,145),(70,146),(71,147),(72,148),(73,110),(74,110),(75,110)],[(65,141),(66,142),(67,143),(68,144),(69,145),(70,146),(71,147),(72,148),(73,149),(74,111)],[(66,142),(67,143),(68,144),(69,145),(70,146),(71,147),(72,148),(73,149)],[(67,143),(68,144),(69,145),(70,146),(71,147),(72,148)],[(68,144),(69,145),(70,146),(71,147)],[(69,145),(70,146)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 77 data special 30 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<77,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 30≤a) (B : a≤30) (ab : a<b) (bc : b<c) (cn : c<77)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 77 a b) :
    special a b c=true∨CutOrSingle 77 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 77 data P (tree_support P M) data_size data_wf special rows 30 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof77_30
