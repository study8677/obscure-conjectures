import FastTree199
import FastQuadraticChunks
import FastLower199_32_33
import FastLower199_32_77

namespace A359009.FastProof199_32
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices199 FastTree199
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 33 [] ++ (FastLower199_32_33.dataRows ++ (FastLower199_32_77.dataRows ++ (List.replicate 99 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 199 data special 32 rows=true := by
  change (FastReducedQuadratic.checkRows s 199 data special 32 0 (List.replicate 33 [] ++ (FastLower199_32_33.dataRows ++ (FastLower199_32_77.dataRows ++ (List.replicate 99 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 199 data special 32 0 33 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 199 data special 32 33 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower199_32_33.valid,FastLower199_32_33.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 199 data special 32 77 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower199_32_77.valid,FastLower199_32_77.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 199 data special 32 100 _=true
  exact FastQuadraticChunks.empty_suffix s 199 data special 32 100 99 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<199,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 32≤a) (B : a≤32) (ab : a<b) (bc : b<c) (cn : c<199)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 199 a b) :
    special a b c=true∨CutOrSingle 199 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 199 data P (tree_support P M) data_size data_wf special rows 32 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof199_32
