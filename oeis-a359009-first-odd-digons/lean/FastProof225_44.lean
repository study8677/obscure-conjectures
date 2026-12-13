import FastTree225
import FastQuadraticChunks
import FastLower225_44_45
import FastLower225_44_96

namespace A359009.FastProof225_44
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices225 FastTree225
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 45 [] ++ (FastLower225_44_45.dataRows ++ (FastLower225_44_96.dataRows ++ (List.replicate 112 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 225 data special 44 rows=true := by
  change (FastReducedQuadratic.checkRows s 225 data special 44 0 (List.replicate 45 [] ++ (FastLower225_44_45.dataRows ++ (FastLower225_44_96.dataRows ++ (List.replicate 112 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 225 data special 44 0 45 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 225 data special 44 45 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower225_44_45.valid,FastLower225_44_45.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 225 data special 44 96 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower225_44_96.valid,FastLower225_44_96.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 225 data special 44 113 _=true
  exact FastQuadraticChunks.empty_suffix s 225 data special 44 113 112 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<225,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 44≤a) (B : a≤44) (ab : a<b) (bc : b<c) (cn : c<225)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 225 a b) :
    special a b c=true∨CutOrSingle 225 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 225 data P (tree_support P M) data_size data_wf special rows 44 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof225_44
