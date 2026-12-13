import FastTree191
import FastQuadraticChunks
import FastLower191_10_11
import FastLower191_10_37

namespace A359009.FastProof191_10
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices191 FastTree191
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 11 [] ++ (FastLower191_10_11.dataRows ++ (FastLower191_10_37.dataRows ++ (List.replicate 95 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 191 data special 10 rows=true := by
  change (FastReducedQuadratic.checkRows s 191 data special 10 0 (List.replicate 11 [] ++ (FastLower191_10_11.dataRows ++ (FastLower191_10_37.dataRows ++ (List.replicate 95 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 191 data special 10 0 11 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 191 data special 10 11 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower191_10_11.valid,FastLower191_10_11.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 191 data special 10 37 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower191_10_37.valid,FastLower191_10_37.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 191 data special 10 96 _=true
  exact FastQuadraticChunks.empty_suffix s 191 data special 10 96 95 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<191,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 10≤a) (B : a≤10) (ab : a<b) (bc : b<c) (cn : c<191)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 191 a b) :
    special a b c=true∨CutOrSingle 191 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 191 data P (tree_support P M) data_size data_wf special rows 10 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof191_10
