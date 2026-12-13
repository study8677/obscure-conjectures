import FastTree167
import FastFactoredChunks
import FastLower167_7_8
import FastLower167_7_17

namespace A359009.FastProof167_7
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices167 FastTree167
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 8 [] ++ (FastLower167_7_8.dataRows ++ (FastLower167_7_17.dataRows ++ (List.replicate 83 [])))]
theorem checked : FastReducedFactored.checkBlocks s 167 data special 7 rows=true := by
  change (FastReducedFactored.checkRows s 167 data special 7 0 (List.replicate 8 [] ++ (FastLower167_7_8.dataRows ++ (FastLower167_7_17.dataRows ++ (List.replicate 83 [])))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 167 data special 7 0 8 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 167 data special 7 8 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower167_7_8.valid,FastLower167_7_8.count,Bool.true_and]
  change FastReducedFactored.checkRows s 167 data special 7 17 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower167_7_17.valid,FastLower167_7_17.count,Bool.true_and]
  change FastReducedFactored.checkRows s 167 data special 7 84 _=true
  exact FastFactoredChunks.empty_suffix s 167 data special 7 84 83 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<167,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 7≤a) (B : a≤7) (ab : a<b) (bc : b<c) (cn : c<167)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 167 a b) :
    special a b c=true∨CutOrSingle 167 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 167 data P (tree_support P M) data_size data_wf special rows 7 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof167_7
