import FastTree167
import FastFactoredChunks
import FastLower167_26_27
import FastLower167_26_39

namespace A359009.FastProof167_26
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices167 FastTree167
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 27 [] ++ (FastLower167_26_27.dataRows ++ (FastLower167_26_39.dataRows ++ (List.replicate 83 [])))]
theorem checked : FastReducedFactored.checkBlocks s 167 data special 26 rows=true := by
  change (FastReducedFactored.checkRows s 167 data special 26 0 (List.replicate 27 [] ++ (FastLower167_26_27.dataRows ++ (FastLower167_26_39.dataRows ++ (List.replicate 83 [])))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 167 data special 26 0 27 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 167 data special 26 27 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower167_26_27.valid,FastLower167_26_27.count,Bool.true_and]
  change FastReducedFactored.checkRows s 167 data special 26 39 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower167_26_39.valid,FastLower167_26_39.count,Bool.true_and]
  change FastReducedFactored.checkRows s 167 data special 26 84 _=true
  exact FastFactoredChunks.empty_suffix s 167 data special 26 84 83 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<167,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 26≤a) (B : a≤26) (ab : a<b) (bc : b<c) (cn : c<167)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 167 a b) :
    special a b c=true∨CutOrSingle 167 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 167 data P (tree_support P M) data_size data_wf special rows 26 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof167_26
