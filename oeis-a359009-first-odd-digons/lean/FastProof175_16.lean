import FastTree175
import FastQuadraticChunks
import FastLower175_16_17
import FastLower175_16_52

namespace A359009.FastProof175_16
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices175 FastTree175
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 17 [] ++ (FastLower175_16_17.dataRows ++ (FastLower175_16_52.dataRows ++ (List.replicate 87 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 175 data special 16 rows=true := by
  change (FastReducedQuadratic.checkRows s 175 data special 16 0 (List.replicate 17 [] ++ (FastLower175_16_17.dataRows ++ (FastLower175_16_52.dataRows ++ (List.replicate 87 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 175 data special 16 0 17 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 175 data special 16 17 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower175_16_17.valid,FastLower175_16_17.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 175 data special 16 52 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower175_16_52.valid,FastLower175_16_52.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 175 data special 16 88 _=true
  exact FastQuadraticChunks.empty_suffix s 175 data special 16 88 87 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<175,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 16≤a) (B : a≤16) (ab : a<b) (bc : b<c) (cn : c<175)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 175 a b) :
    special a b c=true∨CutOrSingle 175 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 175 data P (tree_support P M) data_size data_wf special rows 16 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof175_16
