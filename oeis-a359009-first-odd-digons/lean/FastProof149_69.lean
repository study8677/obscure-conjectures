import FastTree149
import FastReducedQuadratic

namespace A359009.FastProof149_69
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices149 FastTree149
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(140,22638),(141,22639),(142,22640),(143,22641),(144,22642),(145,22643),(146,22569),(147,22569),(148,22569),(149,22569)],[(141,22639),(142,22640),(143,22641),(144,22642),(145,22643),(146,22644),(147,22570),(148,22570)],[(142,22640),(143,22641),(144,22642),(145,22643),(146,22644),(147,22645)],[(143,22641),(144,22642),(145,22643),(146,22644)],[(144,22642),(145,22643)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 149 data special 69 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<149,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 69≤a) (B : a≤69) (ab : a<b) (bc : b<c) (cn : c<149)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 149 a b) :
    special a b c=true∨CutOrSingle 149 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 149 data P (tree_support P M) data_size data_wf special rows 69 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof149_69
