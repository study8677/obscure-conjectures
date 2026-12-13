import FastTree227
import FastReducedBool

namespace A359009.FastProof227_105
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices227 FastTree227
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(212,438),(213,439),(214,440),(215,441),(216,442),(217,443),(218,444),(219,445),(220,446),(221,333),(222,333),(223,333),(224,333),(225,333),(226,333),(227,333)],[(213,439),(214,440),(215,441),(216,442),(217,443),(218,444),(219,445),(220,446),(221,447),(222,334),(223,334),(224,334),(225,334),(226,334)],[(214,440),(215,441),(216,442),(217,443),(218,444),(219,445),(220,446),(221,447),(222,448),(223,335),(224,335),(225,335)],[(215,441),(216,442),(217,443),(218,444),(219,445),(220,446),(221,447),(222,448),(223,449),(224,336)],[(216,442),(217,443),(218,444),(219,445),(220,446),(221,447),(222,448),(223,449)],[(217,443),(218,444),(219,445),(220,446),(221,447),(222,448)],[(218,444),(219,445),(220,446),(221,447)],[(219,445),(220,446)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 227 data special 105 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<227,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 105≤a) (B : a≤105) (ab : a<b) (bc : b<c) (cn : c<227)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 227 a b) :
    special a b c=true∨CutOrSingle 227 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 227 data P (tree_support P M) data_size data_wf special rows 105 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof227_105
