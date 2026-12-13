import FastTree233
import FastReducedBool

namespace A359009.FastProof233_108
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices233 FastTree233
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(218,450),(219,451),(220,452),(221,453),(222,454),(223,455),(224,456),(225,457),(226,458),(227,342),(228,342),(229,342),(230,342),(231,342),(232,342),(233,342)],[(219,451),(220,452),(221,453),(222,454),(223,455),(224,456),(225,457),(226,458),(227,459),(228,343),(229,343),(230,343),(231,343),(232,343)],[(220,452),(221,453),(222,454),(223,455),(224,456),(225,457),(226,458),(227,459),(228,460),(229,344),(230,344),(231,344)],[(221,453),(222,454),(223,455),(224,456),(225,457),(226,458),(227,459),(228,460),(229,461),(230,345)],[(222,454),(223,455),(224,456),(225,457),(226,458),(227,459),(228,460),(229,461)],[(223,455),(224,456),(225,457),(226,458),(227,459),(228,460)],[(224,456),(225,457),(226,458),(227,459)],[(225,457),(226,458)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 233 data special 108 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<233,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 108≤a) (B : a≤108) (ab : a<b) (bc : b<c) (cn : c<233)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 233 a b) :
    special a b c=true∨CutOrSingle 233 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 233 data P (tree_support P M) data_size data_wf special rows 108 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof233_108
