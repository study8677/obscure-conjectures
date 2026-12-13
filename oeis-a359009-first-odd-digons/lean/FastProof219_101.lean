import FastTree219
import FastReducedQuadratic

namespace A359009.FastProof219_101
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices219 FastTree219
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(204,48602),(205,48603),(206,48604),(207,48605),(208,48606),(209,48607),(210,48608),(211,48609),(212,48610),(213,48501),(214,48501),(216,48501),(218,48501),(219,48501)],[(205,48603),(206,48604),(207,48605),(208,48606),(209,48607),(210,48608),(211,48609),(212,48610),(213,48611),(214,48502),(215,48502),(217,48502),(218,48502)],[(206,48604),(207,48605),(208,48606),(209,48607),(210,48608),(211,48609),(212,48610),(213,48611),(214,48612),(215,48503),(216,48503),(217,48503)],[(207,48605),(208,48606),(209,48607),(210,48608),(211,48609),(212,48610),(213,48611),(214,48612),(215,48613),(216,48504)],[(208,48606),(209,48607),(210,48608),(211,48609),(212,48610),(213,48611),(214,48612),(215,48613)],[(209,48607),(210,48608),(211,48609),(212,48610),(213,48611),(214,48612)],[(210,48608),(211,48609),(212,48610),(213,48611)],[(211,48609),(212,48610)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 219 data special 101 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<219,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 101≤a) (B : a≤101) (ab : a<b) (bc : b<c) (cn : c<219)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 219 a b) :
    special a b c=true∨CutOrSingle 219 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 219 data P (tree_support P M) data_size data_wf special rows 101 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof219_101
