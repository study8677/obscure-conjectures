import FastTree83

namespace A359009.FastProof83_34
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices83 FastTree83
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(70,152),(71,153),(72,154),(73,155),(74,156),(75,157),(76,158),(77,159),(78,118),(79,118),(80,118),(81,118),(82,118),(83,118)],[(71,153),(72,154),(73,155),(74,156),(75,157),(76,158),(77,159),(78,160),(79,119),(80,119),(81,119),(82,119)],[(72,154),(73,155),(74,156),(75,157),(76,158),(77,159),(78,160),(79,161),(80,120),(81,120)],[(73,155),(74,156),(75,157),(76,158),(77,159),(78,160),(79,161),(80,162)],[(74,156),(75,157),(76,158),(77,159),(78,160),(79,161)],[(75,157),(76,158),(77,159),(78,160)],[(76,158),(77,159)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReduced.checkBlocks s 83 data special 34 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<83,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 34≤a) (B : a≤34) (ab : a<b) (bc : b<c) (cn : c<83)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 83 a b) :
    special a b c=true∨CutOrSingle 83 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 83 data P (tree_support P M) data_size data_wf special rows 34 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof83_34
