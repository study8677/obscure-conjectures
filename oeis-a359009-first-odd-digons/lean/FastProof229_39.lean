import FastTree229
import FastBoolChunks
import FastLower229_39_40
import FastLower229_39_62

namespace A359009.FastProof229_39
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices229 FastTree229
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 40 [] ++ (FastLower229_39_40.dataRows ++ (FastLower229_39_62.dataRows ++ (List.replicate 114 [])))]
theorem checked : FastReducedBool.checkBlocks s 229 data special 39 rows=true := by
  change (FastReducedBool.checkRows s 229 data special 39 0 (List.replicate 40 [] ++ (FastLower229_39_40.dataRows ++ (FastLower229_39_62.dataRows ++ (List.replicate 114 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 229 data special 39 0 40 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 229 data special 39 40 _=true
  rw [FastBoolChunks.checkRows_append,FastLower229_39_40.valid,FastLower229_39_40.count,Bool.true_and]
  change FastReducedBool.checkRows s 229 data special 39 62 _=true
  rw [FastBoolChunks.checkRows_append,FastLower229_39_62.valid,FastLower229_39_62.count,Bool.true_and]
  change FastReducedBool.checkRows s 229 data special 39 115 _=true
  exact FastBoolChunks.empty_suffix s 229 data special 39 115 114 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<229,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 39≤a) (B : a≤39) (ab : a<b) (bc : b<c) (cn : c<229)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 229 a b) :
    special a b c=true∨CutOrSingle 229 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 229 data P (tree_support P M) data_size data_wf special rows 39 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof229_39
