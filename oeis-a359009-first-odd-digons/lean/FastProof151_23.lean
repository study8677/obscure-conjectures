import FastTree151
import FastFactoredChunks
import FastLower151_23_24
import FastLower151_23_38

namespace A359009.FastProof151_23
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices151 FastTree151
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 24 [] ++ (FastLower151_23_24.dataRows ++ (FastLower151_23_38.dataRows ++ (List.replicate 75 [])))]
theorem checked : FastReducedFactored.checkBlocks s 151 data special 23 rows=true := by
  change (FastReducedFactored.checkRows s 151 data special 23 0 (List.replicate 24 [] ++ (FastLower151_23_24.dataRows ++ (FastLower151_23_38.dataRows ++ (List.replicate 75 [])))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 151 data special 23 0 24 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 151 data special 23 24 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower151_23_24.valid,FastLower151_23_24.count,Bool.true_and]
  change FastReducedFactored.checkRows s 151 data special 23 38 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower151_23_38.valid,FastLower151_23_38.count,Bool.true_and]
  change FastReducedFactored.checkRows s 151 data special 23 76 _=true
  exact FastFactoredChunks.empty_suffix s 151 data special 23 76 75 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<151,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 23≤a) (B : a≤23) (ab : a<b) (bc : b<c) (cn : c<151)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 151 a b) :
    special a b c=true∨CutOrSingle 151 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 151 data P (tree_support P M) data_size data_wf special rows 23 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof151_23
