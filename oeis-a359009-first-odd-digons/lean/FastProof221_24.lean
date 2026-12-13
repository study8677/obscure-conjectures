import FastTree221
import FastQuadraticChunks
import FastLower221_24_25
import FastLower221_24_52

namespace A359009.FastProof221_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices221 FastTree221
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 25 [] ++ (FastLower221_24_25.dataRows ++ (FastLower221_24_52.dataRows ++ (List.replicate 110 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 221 data special 24 rows=true := by
  change (FastReducedQuadratic.checkRows s 221 data special 24 0 (List.replicate 25 [] ++ (FastLower221_24_25.dataRows ++ (FastLower221_24_52.dataRows ++ (List.replicate 110 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 221 data special 24 0 25 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 221 data special 24 25 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower221_24_25.valid,FastLower221_24_25.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 221 data special 24 52 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower221_24_52.valid,FastLower221_24_52.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 221 data special 24 111 _=true
  exact FastQuadraticChunks.empty_suffix s 221 data special 24 111 110 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<221,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 24≤a) (B : a≤24) (ab : a<b) (bc : b<c) (cn : c<221)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 221 a b) :
    special a b c=true∨CutOrSingle 221 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 221 data P (tree_support P M) data_size data_wf special rows 24 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof221_24
