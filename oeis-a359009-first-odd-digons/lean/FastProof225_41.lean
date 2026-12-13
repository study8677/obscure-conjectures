import FastTree225
import FastQuadraticChunks
import FastLower225_41_42
import FastLower225_41_86

namespace A359009.FastProof225_41
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices225 FastTree225
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 42 [] ++ (FastLower225_41_42.dataRows ++ (FastLower225_41_86.dataRows ++ (List.replicate 112 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 225 data special 41 rows=true := by
  change (FastReducedQuadratic.checkRows s 225 data special 41 0 (List.replicate 42 [] ++ (FastLower225_41_42.dataRows ++ (FastLower225_41_86.dataRows ++ (List.replicate 112 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 225 data special 41 0 42 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 225 data special 41 42 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower225_41_42.valid,FastLower225_41_42.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 225 data special 41 86 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower225_41_86.valid,FastLower225_41_86.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 225 data special 41 113 _=true
  exact FastQuadraticChunks.empty_suffix s 225 data special 41 113 112 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<225,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 41≤a) (B : a≤41) (ab : a<b) (bc : b<c) (cn : c<225)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 225 a b) :
    special a b c=true∨CutOrSingle 225 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 225 data P (tree_support P M) data_size data_wf special rows 41 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof225_41
