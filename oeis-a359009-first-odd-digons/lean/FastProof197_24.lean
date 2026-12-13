import FastTree197
import FastQuadraticChunks
import FastLower197_24_25
import FastLower197_24_58

namespace A359009.FastProof197_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices197 FastTree197
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 25 [] ++ (FastLower197_24_25.dataRows ++ (FastLower197_24_58.dataRows ++ (List.replicate 98 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 197 data special 24 rows=true := by
  change (FastReducedQuadratic.checkRows s 197 data special 24 0 (List.replicate 25 [] ++ (FastLower197_24_25.dataRows ++ (FastLower197_24_58.dataRows ++ (List.replicate 98 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 197 data special 24 0 25 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 197 data special 24 25 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower197_24_25.valid,FastLower197_24_25.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 197 data special 24 58 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower197_24_58.valid,FastLower197_24_58.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 197 data special 24 99 _=true
  exact FastQuadraticChunks.empty_suffix s 197 data special 24 99 98 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<197,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 24≤a) (B : a≤24) (ab : a<b) (bc : b<c) (cn : c<197)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 197 a b) :
    special a b c=true∨CutOrSingle 197 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 197 data P (tree_support P M) data_size data_wf special rows 24 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof197_24
