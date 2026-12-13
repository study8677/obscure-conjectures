import FastTree173
import FastBoolChunks
import FastLower173_27_28
import FastLower173_27_57

namespace A359009.FastProof173_27
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices173 FastTree173
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 28 [] ++ (FastLower173_27_28.dataRows ++ (FastLower173_27_57.dataRows ++ (List.replicate 86 [])))]
theorem checked : FastReducedBool.checkBlocks s 173 data special 27 rows=true := by
  change (FastReducedBool.checkRows s 173 data special 27 0 (List.replicate 28 [] ++ (FastLower173_27_28.dataRows ++ (FastLower173_27_57.dataRows ++ (List.replicate 86 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 173 data special 27 0 28 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 173 data special 27 28 _=true
  rw [FastBoolChunks.checkRows_append,FastLower173_27_28.valid,FastLower173_27_28.count,Bool.true_and]
  change FastReducedBool.checkRows s 173 data special 27 57 _=true
  rw [FastBoolChunks.checkRows_append,FastLower173_27_57.valid,FastLower173_27_57.count,Bool.true_and]
  change FastReducedBool.checkRows s 173 data special 27 87 _=true
  exact FastBoolChunks.empty_suffix s 173 data special 27 87 86 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<173,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 27≤a) (B : a≤27) (ab : a<b) (bc : b<c) (cn : c<173)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 173 a b) :
    special a b c=true∨CutOrSingle 173 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 173 data P (tree_support P M) data_size data_wf special rows 27 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof173_27
