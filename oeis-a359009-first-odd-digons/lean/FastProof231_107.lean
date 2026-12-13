import FastTree231
import FastReducedBool

namespace A359009.FastProof231_107
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(216,446),(217,447),(218,448),(219,449),(220,450),(221,451),(222,452),(223,453),(224,454),(225,339),(226,339),(227,339),(228,339),(229,339),(230,339),(231,339)],[(217,447),(218,448),(219,449),(220,450),(221,451),(222,452),(223,453),(224,454),(225,455),(226,340),(227,340),(228,340),(229,340),(230,340)],[(218,448),(219,449),(220,450),(221,451),(222,452),(223,453),(224,454),(225,455),(226,456),(227,341),(228,341),(229,341)],[(219,449),(220,450),(221,451),(222,452),(223,453),(224,454),(225,455),(226,456),(227,457),(228,342)],[(220,450),(221,451),(222,452),(223,453),(224,454),(225,455),(226,456),(227,457)],[(221,451),(222,452),(223,453),(224,454),(225,455),(226,456)],[(222,452),(223,453),(224,454),(225,455)],[(223,453),(224,454)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 231 data special 107 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<231,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 107≤a) (B : a≤107) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 231 data P (tree_support P M) data_size data_wf special rows 107 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof231_107
