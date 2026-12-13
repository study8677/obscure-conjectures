import FastTree217
import FastReducedQuadratic

namespace A359009.FastProof217_100
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices217 FastTree217
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(202,47724),(203,47725),(204,47726),(205,47727),(206,47728),(207,47729),(208,47730),(209,47731),(210,47732),(211,47624),(212,47624),(214,47624),(216,47624),(217,47624)],[(203,47725),(204,47726),(205,47727),(206,47728),(207,47729),(208,47730),(209,47731),(210,47732),(211,47733),(212,47625),(213,47625),(215,47625),(216,47625)],[(204,47726),(205,47727),(206,47728),(207,47729),(208,47730),(209,47731),(210,47732),(211,47733),(212,47734),(213,47626),(214,47626),(215,47626)],[(205,47727),(206,47728),(207,47729),(208,47730),(209,47731),(210,47732),(211,47733),(212,47734),(213,47735),(214,47627)],[(206,47728),(207,47729),(208,47730),(209,47731),(210,47732),(211,47733),(212,47734),(213,47735)],[(207,47729),(208,47730),(209,47731),(210,47732),(211,47733),(212,47734)],[(208,47730),(209,47731),(210,47732),(211,47733)],[(209,47731),(210,47732)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 217 data special 100 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<217,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 100≤a) (B : a≤100) (ab : a<b) (bc : b<c) (cn : c<217)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 217 a b) :
    special a b c=true∨CutOrSingle 217 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 217 data P (tree_support P M) data_size data_wf special rows 100 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof217_100
