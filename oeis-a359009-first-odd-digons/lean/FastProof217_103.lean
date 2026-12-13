import FastTree217
import FastReducedQuadratic

namespace A359009.FastProof217_103
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices217 FastTree217
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(208,47730),(209,47731),(210,47732),(211,47733),(212,47734),(213,47735),(214,47627),(215,47627),(216,47627),(217,47627)],[(209,47731),(210,47732),(211,47733),(212,47734),(213,47735),(214,47736),(215,47628),(216,47628)],[(210,47732),(211,47733),(212,47734),(213,47735),(214,47736),(215,47737)],[(211,47733),(212,47734),(213,47735),(214,47736)],[(212,47734),(213,47735)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 217 data special 103 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<217,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 103≤a) (B : a≤103) (ab : a<b) (bc : b<c) (cn : c<217)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 217 a b) :
    special a b c=true∨CutOrSingle 217 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 217 data P (tree_support P M) data_size data_wf special rows 103 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof217_103
