import FastTree229
import FastReducedBool

namespace A359009.FastProof229_106
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices229 FastTree229
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(214,442),(215,443),(216,444),(217,445),(218,446),(219,447),(220,448),(221,449),(222,450),(223,336),(224,336),(225,336),(226,336),(227,336),(228,336),(229,336)],[(215,443),(216,444),(217,445),(218,446),(219,447),(220,448),(221,449),(222,450),(223,451),(224,337),(225,337),(226,337),(227,337),(228,337)],[(216,444),(217,445),(218,446),(219,447),(220,448),(221,449),(222,450),(223,451),(224,452),(225,338),(226,338),(227,338)],[(217,445),(218,446),(219,447),(220,448),(221,449),(222,450),(223,451),(224,452),(225,453),(226,339)],[(218,446),(219,447),(220,448),(221,449),(222,450),(223,451),(224,452),(225,453)],[(219,447),(220,448),(221,449),(222,450),(223,451),(224,452)],[(220,448),(221,449),(222,450),(223,451)],[(221,449),(222,450)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 229 data special 106 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<229,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 106≤a) (B : a≤106) (ab : a<b) (bc : b<c) (cn : c<229)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 229 a b) :
    special a b c=true∨CutOrSingle 229 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 229 data P (tree_support P M) data_size data_wf special rows 106 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof229_106
