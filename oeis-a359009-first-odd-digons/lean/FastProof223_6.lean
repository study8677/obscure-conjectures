import FastTree223
import FastQuadraticChunks
import FastLower223_6_7
import FastLower223_6_24

namespace A359009.FastProof223_6
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices223 FastTree223
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 7 [] ++ (FastLower223_6_7.dataRows ++ (FastLower223_6_24.dataRows ++ (List.replicate 111 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 223 data special 6 rows=true := by
  change (FastReducedQuadratic.checkRows s 223 data special 6 0 (List.replicate 7 [] ++ (FastLower223_6_7.dataRows ++ (FastLower223_6_24.dataRows ++ (List.replicate 111 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 223 data special 6 0 7 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 223 data special 6 7 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower223_6_7.valid,FastLower223_6_7.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 223 data special 6 24 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower223_6_24.valid,FastLower223_6_24.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 223 data special 6 112 _=true
  exact FastQuadraticChunks.empty_suffix s 223 data special 6 112 111 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<223,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 6≤a) (B : a≤6) (ab : a<b) (bc : b<c) (cn : c<223)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 223 a b) :
    special a b c=true∨CutOrSingle 223 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 223 data P (tree_support P M) data_size data_wf special rows 6 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof223_6
