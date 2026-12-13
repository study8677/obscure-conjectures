import FastTree229
import FastBoolChunks
import FastLower229_16_17
import FastLower229_16_29
import FastLower229_16_58

namespace A359009.FastProof229_16
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices229 FastTree229
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 17 [] ++ (FastLower229_16_17.dataRows ++ (FastLower229_16_29.dataRows ++ (FastLower229_16_58.dataRows ++ (List.replicate 114 []))))]
theorem checked : FastReducedBool.checkBlocks s 229 data special 16 rows=true := by
  change (FastReducedBool.checkRows s 229 data special 16 0 (List.replicate 17 [] ++ (FastLower229_16_17.dataRows ++ (FastLower229_16_29.dataRows ++ (FastLower229_16_58.dataRows ++ (List.replicate 114 []))))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 229 data special 16 0 17 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 229 data special 16 17 _=true
  rw [FastBoolChunks.checkRows_append,FastLower229_16_17.valid,FastLower229_16_17.count,Bool.true_and]
  change FastReducedBool.checkRows s 229 data special 16 29 _=true
  rw [FastBoolChunks.checkRows_append,FastLower229_16_29.valid,FastLower229_16_29.count,Bool.true_and]
  change FastReducedBool.checkRows s 229 data special 16 58 _=true
  rw [FastBoolChunks.checkRows_append,FastLower229_16_58.valid,FastLower229_16_58.count,Bool.true_and]
  change FastReducedBool.checkRows s 229 data special 16 115 _=true
  exact FastBoolChunks.empty_suffix s 229 data special 16 115 114 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<229,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 16≤a) (B : a≤16) (ab : a<b) (bc : b<c) (cn : c<229)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 229 a b) :
    special a b c=true∨CutOrSingle 229 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 229 data P (tree_support P M) data_size data_wf special rows 16 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof229_16
