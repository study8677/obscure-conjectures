import FastTree171
import FastBoolChunks
import FastLower171_12_13
import FastLower171_12_30

namespace A359009.FastProof171_12
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices171 FastTree171
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 13 [] ++ (FastLower171_12_13.dataRows ++ (FastLower171_12_30.dataRows ++ (List.replicate 85 [])))]
theorem checked : FastReducedBool.checkBlocks s 171 data special 12 rows=true := by
  change (FastReducedBool.checkRows s 171 data special 12 0 (List.replicate 13 [] ++ (FastLower171_12_13.dataRows ++ (FastLower171_12_30.dataRows ++ (List.replicate 85 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 171 data special 12 0 13 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 171 data special 12 13 _=true
  rw [FastBoolChunks.checkRows_append,FastLower171_12_13.valid,FastLower171_12_13.count,Bool.true_and]
  change FastReducedBool.checkRows s 171 data special 12 30 _=true
  rw [FastBoolChunks.checkRows_append,FastLower171_12_30.valid,FastLower171_12_30.count,Bool.true_and]
  change FastReducedBool.checkRows s 171 data special 12 86 _=true
  exact FastBoolChunks.empty_suffix s 171 data special 12 86 85 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<171,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 12≤a) (B : a≤12) (ab : a<b) (bc : b<c) (cn : c<171)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 171 a b) :
    special a b c=true∨CutOrSingle 171 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 171 data P (tree_support P M) data_size data_wf special rows 12 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof171_12
