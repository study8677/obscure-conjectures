import FastTree223
import FastReducedQuadratic

namespace A359009.FastProof223_104
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices223 FastTree223
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(210,50384),(211,50385),(212,50386),(213,50387),(214,50388),(215,50389),(216,50390),(217,50391),(218,50280),(219,50280),(221,50280),(222,50280),(223,50280)],[(211,50385),(212,50386),(213,50387),(214,50388),(215,50389),(216,50390),(217,50391),(218,50392),(219,50281),(220,50281),(221,50281),(222,50281)],[(212,50386),(213,50387),(214,50388),(215,50389),(216,50390),(217,50391),(218,50392),(219,50393),(220,50282),(221,50282)],[(213,50387),(214,50388),(215,50389),(216,50390),(217,50391),(218,50392),(219,50393),(220,50394)],[(214,50388),(215,50389),(216,50390),(217,50391),(218,50392),(219,50393)],[(215,50389),(216,50390),(217,50391),(218,50392)],[(216,50390),(217,50391)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 223 data special 104 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<223,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 104≤a) (B : a≤104) (ab : a<b) (bc : b<c) (cn : c<223)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 223 a b) :
    special a b c=true∨CutOrSingle 223 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 223 data P (tree_support P M) data_size data_wf special rows 104 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof223_104
