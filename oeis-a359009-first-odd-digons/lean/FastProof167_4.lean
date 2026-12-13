import FastTree167
import FastFactoredChunks
import FastLower167_4_5
import FastLower167_4_16

namespace A359009.FastProof167_4
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices167 FastTree167
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 5 [] ++ (FastLower167_4_5.dataRows ++ (FastLower167_4_16.dataRows ++ (List.replicate 83 [])))]
theorem checked : FastReducedFactored.checkBlocks s 167 data special 4 rows=true := by
  change (FastReducedFactored.checkRows s 167 data special 4 0 (List.replicate 5 [] ++ (FastLower167_4_5.dataRows ++ (FastLower167_4_16.dataRows ++ (List.replicate 83 [])))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 167 data special 4 0 5 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 167 data special 4 5 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower167_4_5.valid,FastLower167_4_5.count,Bool.true_and]
  change FastReducedFactored.checkRows s 167 data special 4 16 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower167_4_16.valid,FastLower167_4_16.count,Bool.true_and]
  change FastReducedFactored.checkRows s 167 data special 4 84 _=true
  exact FastFactoredChunks.empty_suffix s 167 data special 4 84 83 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<167,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 4≤a) (B : a≤4) (ab : a<b) (bc : b<c) (cn : c<167)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 167 a b) :
    special a b c=true∨CutOrSingle 167 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 167 data P (tree_support P M) data_size data_wf special rows 4 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof167_4
