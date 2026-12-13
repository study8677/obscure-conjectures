import FastTree227
import FastBoolChunks
import FastLower227_22_23
import FastLower227_22_37
import FastLower227_22_76

namespace A359009.FastProof227_22
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices227 FastTree227
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 23 [] ++ (FastLower227_22_23.dataRows ++ (FastLower227_22_37.dataRows ++ (FastLower227_22_76.dataRows ++ (List.replicate 113 []))))]
theorem checked : FastReducedBool.checkBlocks s 227 data special 22 rows=true := by
  change (FastReducedBool.checkRows s 227 data special 22 0 (List.replicate 23 [] ++ (FastLower227_22_23.dataRows ++ (FastLower227_22_37.dataRows ++ (FastLower227_22_76.dataRows ++ (List.replicate 113 []))))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 227 data special 22 0 23 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 227 data special 22 23 _=true
  rw [FastBoolChunks.checkRows_append,FastLower227_22_23.valid,FastLower227_22_23.count,Bool.true_and]
  change FastReducedBool.checkRows s 227 data special 22 37 _=true
  rw [FastBoolChunks.checkRows_append,FastLower227_22_37.valid,FastLower227_22_37.count,Bool.true_and]
  change FastReducedBool.checkRows s 227 data special 22 76 _=true
  rw [FastBoolChunks.checkRows_append,FastLower227_22_76.valid,FastLower227_22_76.count,Bool.true_and]
  change FastReducedBool.checkRows s 227 data special 22 114 _=true
  exact FastBoolChunks.empty_suffix s 227 data special 22 114 113 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<227,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 22≤a) (B : a≤22) (ab : a<b) (bc : b<c) (cn : c<227)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 227 a b) :
    special a b c=true∨CutOrSingle 227 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 227 data P (tree_support P M) data_size data_wf special rows 22 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof227_22
