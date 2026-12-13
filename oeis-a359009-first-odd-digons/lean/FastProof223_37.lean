import FastTree223
import FastQuadraticChunks
import FastLower223_37_38
import FastLower223_37_75

namespace A359009.FastProof223_37
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices223 FastTree223
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 38 [] ++ (FastLower223_37_38.dataRows ++ (FastLower223_37_75.dataRows ++ (List.replicate 111 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 223 data special 37 rows=true := by
  change (FastReducedQuadratic.checkRows s 223 data special 37 0 (List.replicate 38 [] ++ (FastLower223_37_38.dataRows ++ (FastLower223_37_75.dataRows ++ (List.replicate 111 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 223 data special 37 0 38 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 223 data special 37 38 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower223_37_38.valid,FastLower223_37_38.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 223 data special 37 75 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower223_37_75.valid,FastLower223_37_75.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 223 data special 37 112 _=true
  exact FastQuadraticChunks.empty_suffix s 223 data special 37 112 111 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<223,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 37≤a) (B : a≤37) (ab : a<b) (bc : b<c) (cn : c<223)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 223 a b) :
    special a b c=true∨CutOrSingle 223 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 223 data P (tree_support P M) data_size data_wf special rows 37 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof223_37
