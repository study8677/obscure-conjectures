import FastTree229
import FastBoolChunks
import FastLower229_10_11
import FastLower229_10_21
import FastLower229_10_48

namespace A359009.FastProof229_10
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices229 FastTree229
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 11 [] ++ (FastLower229_10_11.dataRows ++ (FastLower229_10_21.dataRows ++ (FastLower229_10_48.dataRows ++ (List.replicate 114 []))))]
theorem checked : FastReducedBool.checkBlocks s 229 data special 10 rows=true := by
  change (FastReducedBool.checkRows s 229 data special 10 0 (List.replicate 11 [] ++ (FastLower229_10_11.dataRows ++ (FastLower229_10_21.dataRows ++ (FastLower229_10_48.dataRows ++ (List.replicate 114 []))))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 229 data special 10 0 11 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 229 data special 10 11 _=true
  rw [FastBoolChunks.checkRows_append,FastLower229_10_11.valid,FastLower229_10_11.count,Bool.true_and]
  change FastReducedBool.checkRows s 229 data special 10 21 _=true
  rw [FastBoolChunks.checkRows_append,FastLower229_10_21.valid,FastLower229_10_21.count,Bool.true_and]
  change FastReducedBool.checkRows s 229 data special 10 48 _=true
  rw [FastBoolChunks.checkRows_append,FastLower229_10_48.valid,FastLower229_10_48.count,Bool.true_and]
  change FastReducedBool.checkRows s 229 data special 10 115 _=true
  exact FastBoolChunks.empty_suffix s 229 data special 10 115 114 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<229,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 10≤a) (B : a≤10) (ab : a<b) (bc : b<c) (cn : c<229)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 229 a b) :
    special a b c=true∨CutOrSingle 229 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 229 data P (tree_support P M) data_size data_wf special rows 10 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof229_10
