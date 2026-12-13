import FastTree151
import FastFactoredChunks
import FastLower151_12_13
import FastLower151_12_23

namespace A359009.FastProof151_12
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices151 FastTree151
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 13 [] ++ (FastLower151_12_13.dataRows ++ (FastLower151_12_23.dataRows ++ (List.replicate 75 [])))]
theorem checked : FastReducedFactored.checkBlocks s 151 data special 12 rows=true := by
  change (FastReducedFactored.checkRows s 151 data special 12 0 (List.replicate 13 [] ++ (FastLower151_12_13.dataRows ++ (FastLower151_12_23.dataRows ++ (List.replicate 75 [])))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 151 data special 12 0 13 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 151 data special 12 13 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower151_12_13.valid,FastLower151_12_13.count,Bool.true_and]
  change FastReducedFactored.checkRows s 151 data special 12 23 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower151_12_23.valid,FastLower151_12_23.count,Bool.true_and]
  change FastReducedFactored.checkRows s 151 data special 12 76 _=true
  exact FastFactoredChunks.empty_suffix s 151 data special 12 76 75 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<151,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 12≤a) (B : a≤12) (ab : a<b) (bc : b<c) (cn : c<151)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 151 a b) :
    special a b c=true∨CutOrSingle 151 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 151 data P (tree_support P M) data_size data_wf special rows 12 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof151_12
