import FastTree231
import FastBoolChunks
import FastLower231_9_10
import FastLower231_9_19
import FastLower231_9_44

namespace A359009.FastProof231_9
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 10 [] ++ (FastLower231_9_10.dataRows ++ (FastLower231_9_19.dataRows ++ (FastLower231_9_44.dataRows ++ (List.replicate 115 []))))]
theorem checked : FastReducedBool.checkBlocks s 231 data special 9 rows=true := by
  change (FastReducedBool.checkRows s 231 data special 9 0 (List.replicate 10 [] ++ (FastLower231_9_10.dataRows ++ (FastLower231_9_19.dataRows ++ (FastLower231_9_44.dataRows ++ (List.replicate 115 []))))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 231 data special 9 0 10 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 231 data special 9 10 _=true
  rw [FastBoolChunks.checkRows_append,FastLower231_9_10.valid,FastLower231_9_10.count,Bool.true_and]
  change FastReducedBool.checkRows s 231 data special 9 19 _=true
  rw [FastBoolChunks.checkRows_append,FastLower231_9_19.valid,FastLower231_9_19.count,Bool.true_and]
  change FastReducedBool.checkRows s 231 data special 9 44 _=true
  rw [FastBoolChunks.checkRows_append,FastLower231_9_44.valid,FastLower231_9_44.count,Bool.true_and]
  change FastReducedBool.checkRows s 231 data special 9 116 _=true
  exact FastBoolChunks.empty_suffix s 231 data special 9 116 115 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<231,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 9≤a) (B : a≤9) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 231 data P (tree_support P M) data_size data_wf special rows 9 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof231_9
