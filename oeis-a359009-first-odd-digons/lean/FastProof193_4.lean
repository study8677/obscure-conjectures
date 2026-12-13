import FastTree193
import FastBoolChunks
import FastLower193_4_5
import FastLower193_4_17

namespace A359009.FastProof193_4
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices193 FastTree193
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 5 [] ++ (FastLower193_4_5.dataRows ++ (FastLower193_4_17.dataRows ++ (List.replicate 96 [])))]
theorem checked : FastReducedBool.checkBlocks s 193 data special 4 rows=true := by
  change (FastReducedBool.checkRows s 193 data special 4 0 (List.replicate 5 [] ++ (FastLower193_4_5.dataRows ++ (FastLower193_4_17.dataRows ++ (List.replicate 96 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 193 data special 4 0 5 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 193 data special 4 5 _=true
  rw [FastBoolChunks.checkRows_append,FastLower193_4_5.valid,FastLower193_4_5.count,Bool.true_and]
  change FastReducedBool.checkRows s 193 data special 4 17 _=true
  rw [FastBoolChunks.checkRows_append,FastLower193_4_17.valid,FastLower193_4_17.count,Bool.true_and]
  change FastReducedBool.checkRows s 193 data special 4 97 _=true
  exact FastBoolChunks.empty_suffix s 193 data special 4 97 96 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<193,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 4≤a) (B : a≤4) (ab : a<b) (bc : b<c) (cn : c<193)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 193 a b) :
    special a b c=true∨CutOrSingle 193 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 193 data P (tree_support P M) data_size data_wf special rows 4 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof193_4
