import FastTree223
import FastQuadraticChunks
import FastLower223_33_34
import FastLower223_33_66

namespace A359009.FastProof223_33
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices223 FastTree223
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 34 [] ++ (FastLower223_33_34.dataRows ++ (FastLower223_33_66.dataRows ++ (List.replicate 111 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 223 data special 33 rows=true := by
  change (FastReducedQuadratic.checkRows s 223 data special 33 0 (List.replicate 34 [] ++ (FastLower223_33_34.dataRows ++ (FastLower223_33_66.dataRows ++ (List.replicate 111 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 223 data special 33 0 34 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 223 data special 33 34 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower223_33_34.valid,FastLower223_33_34.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 223 data special 33 66 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower223_33_66.valid,FastLower223_33_66.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 223 data special 33 112 _=true
  exact FastQuadraticChunks.empty_suffix s 223 data special 33 112 111 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<223,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 33≤a) (B : a≤33) (ab : a<b) (bc : b<c) (cn : c<223)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 223 a b) :
    special a b c=true∨CutOrSingle 223 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 223 data P (tree_support P M) data_size data_wf special rows 33 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof223_33
