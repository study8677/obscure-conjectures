import FastTree143
import FastBoolChunks
import FastLower143_14_15
import FastLower143_14_42

namespace A359009.FastProof143_14
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices143 FastTree143
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 15 [] ++ (FastLower143_14_15.dataRows ++ (FastLower143_14_42.dataRows ++ (List.replicate 71 [])))]
theorem checked : FastReducedBool.checkBlocks s 143 data special 14 rows=true := by
  change (FastReducedBool.checkRows s 143 data special 14 0 (List.replicate 15 [] ++ (FastLower143_14_15.dataRows ++ (FastLower143_14_42.dataRows ++ (List.replicate 71 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 143 data special 14 0 15 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 143 data special 14 15 _=true
  rw [FastBoolChunks.checkRows_append,FastLower143_14_15.valid,FastLower143_14_15.count,Bool.true_and]
  change FastReducedBool.checkRows s 143 data special 14 42 _=true
  rw [FastBoolChunks.checkRows_append,FastLower143_14_42.valid,FastLower143_14_42.count,Bool.true_and]
  change FastReducedBool.checkRows s 143 data special 14 72 _=true
  exact FastBoolChunks.empty_suffix s 143 data special 14 72 71 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<143,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 14≤a) (B : a≤14) (ab : a<b) (bc : b<c) (cn : c<143)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 143 a b) :
    special a b c=true∨CutOrSingle 143 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 143 data P (tree_support P M) data_size data_wf special rows 14 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof143_14
