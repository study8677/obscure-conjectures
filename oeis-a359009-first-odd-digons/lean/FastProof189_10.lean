import FastTree189
import FastQuadraticChunks
import FastLower189_10_11
import FastLower189_10_37

namespace A359009.FastProof189_10
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices189 FastTree189
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 11 [] ++ (FastLower189_10_11.dataRows ++ (FastLower189_10_37.dataRows ++ (List.replicate 94 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 189 data special 10 rows=true := by
  change (FastReducedQuadratic.checkRows s 189 data special 10 0 (List.replicate 11 [] ++ (FastLower189_10_11.dataRows ++ (FastLower189_10_37.dataRows ++ (List.replicate 94 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 189 data special 10 0 11 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 189 data special 10 11 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower189_10_11.valid,FastLower189_10_11.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 189 data special 10 37 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower189_10_37.valid,FastLower189_10_37.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 189 data special 10 95 _=true
  exact FastQuadraticChunks.empty_suffix s 189 data special 10 95 94 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<189,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 10≤a) (B : a≤10) (ab : a<b) (bc : b<c) (cn : c<189)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 189 a b) :
    special a b c=true∨CutOrSingle 189 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 189 data P (tree_support P M) data_size data_wf special rows 10 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof189_10
