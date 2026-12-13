import FastTree221
import FastReducedQuadratic

namespace A359009.FastProof221_103
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices221 FastTree221
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(208,49490),(209,49491),(210,49492),(211,49493),(212,49494),(213,49495),(214,49496),(215,49497),(216,49387),(217,49387),(219,49387),(220,49387),(221,49387)],[(209,49491),(210,49492),(211,49493),(212,49494),(213,49495),(214,49496),(215,49497),(216,49498),(217,49388),(218,49388),(219,49388),(220,49388)],[(210,49492),(211,49493),(212,49494),(213,49495),(214,49496),(215,49497),(216,49498),(217,49499),(218,49389),(219,49389)],[(211,49493),(212,49494),(213,49495),(214,49496),(215,49497),(216,49498),(217,49499),(218,49500)],[(212,49494),(213,49495),(214,49496),(215,49497),(216,49498),(217,49499)],[(213,49495),(214,49496),(215,49497),(216,49498)],[(214,49496),(215,49497)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 221 data special 103 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<221,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 103≤a) (B : a≤103) (ab : a<b) (bc : b<c) (cn : c<221)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 221 a b) :
    special a b c=true∨CutOrSingle 221 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 221 data P (tree_support P M) data_size data_wf special rows 103 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof221_103
