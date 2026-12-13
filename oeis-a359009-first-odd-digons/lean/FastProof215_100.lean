import FastTree215
import FastReducedQuadratic

namespace A359009.FastProof215_100
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices215 FastTree215
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(202,46856),(203,46857),(204,46858),(205,46859),(206,46860),(207,46861),(208,46862),(209,46863),(210,46756),(211,46756),(213,46756),(214,46756),(215,46756)],[(203,46857),(204,46858),(205,46859),(206,46860),(207,46861),(208,46862),(209,46863),(210,46864),(211,46757),(212,46757),(213,46757),(214,46757)],[(204,46858),(205,46859),(206,46860),(207,46861),(208,46862),(209,46863),(210,46864),(211,46865),(212,46758),(213,46758)],[(205,46859),(206,46860),(207,46861),(208,46862),(209,46863),(210,46864),(211,46865),(212,46866)],[(206,46860),(207,46861),(208,46862),(209,46863),(210,46864),(211,46865)],[(207,46861),(208,46862),(209,46863),(210,46864)],[(208,46862),(209,46863)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 215 data special 100 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<215,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 100≤a) (B : a≤100) (ab : a<b) (bc : b<c) (cn : c<215)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 215 a b) :
    special a b c=true∨CutOrSingle 215 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 215 data P (tree_support P M) data_size data_wf special rows 100 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof215_100
