import FastTree79

namespace A359009.FastProof79_33
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices79 FastTree79
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(68,146),(69,147),(70,148),(71,149),(72,150),(73,151),(74,152),(75,113),(76,113),(77,113),(78,113),(79,113)],[(69,147),(70,148),(71,149),(72,150),(73,151),(74,152),(75,153),(76,114),(77,114),(78,114)],[(70,148),(71,149),(72,150),(73,151),(74,152),(75,153),(76,154),(77,115)],[(71,149),(72,150),(73,151),(74,152),(75,153),(76,154)],[(72,150),(73,151),(74,152),(75,153)],[(73,151),(74,152)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 79 data special 33 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<79,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 33≤a) (B : a≤33) (ab : a<b) (bc : b<c) (cn : c<79)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 79 a b) :
    special a b c=true∨CutOrSingle 79 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 79 data P (tree_support P M) data_size data_wf special rows 33 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof79_33
