import FastTree223
import FastQuadraticChunks
import FastLower223_21_22
import FastLower223_21_48

namespace A359009.FastProof223_21
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices223 FastTree223
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 22 [] ++ (FastLower223_21_22.dataRows ++ (FastLower223_21_48.dataRows ++ (List.replicate 111 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 223 data special 21 rows=true := by
  change (FastReducedQuadratic.checkRows s 223 data special 21 0 (List.replicate 22 [] ++ (FastLower223_21_22.dataRows ++ (FastLower223_21_48.dataRows ++ (List.replicate 111 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 223 data special 21 0 22 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 223 data special 21 22 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower223_21_22.valid,FastLower223_21_22.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 223 data special 21 48 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower223_21_48.valid,FastLower223_21_48.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 223 data special 21 112 _=true
  exact FastQuadraticChunks.empty_suffix s 223 data special 21 112 111 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<223,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 21≤a) (B : a≤21) (ab : a<b) (bc : b<c) (cn : c<223)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 223 a b) :
    special a b c=true∨CutOrSingle 223 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 223 data P (tree_support P M) data_size data_wf special rows 21 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof223_21
