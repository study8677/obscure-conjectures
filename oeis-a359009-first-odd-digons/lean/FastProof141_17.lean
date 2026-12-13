import FastTree141
import FastBoolChunks
import FastLower141_17_18
import FastLower141_17_58

namespace A359009.FastProof141_17
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices141 FastTree141
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 18 [] ++ (FastLower141_17_18.dataRows ++ (FastLower141_17_58.dataRows ++ (List.replicate 70 [])))]
theorem checked : FastReducedBool.checkBlocks s 141 data special 17 rows=true := by
  change (FastReducedBool.checkRows s 141 data special 17 0 (List.replicate 18 [] ++ (FastLower141_17_18.dataRows ++ (FastLower141_17_58.dataRows ++ (List.replicate 70 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 141 data special 17 0 18 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 141 data special 17 18 _=true
  rw [FastBoolChunks.checkRows_append,FastLower141_17_18.valid,FastLower141_17_18.count,Bool.true_and]
  change FastReducedBool.checkRows s 141 data special 17 58 _=true
  rw [FastBoolChunks.checkRows_append,FastLower141_17_58.valid,FastLower141_17_58.count,Bool.true_and]
  change FastReducedBool.checkRows s 141 data special 17 71 _=true
  exact FastBoolChunks.empty_suffix s 141 data special 17 71 70 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<141,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 17≤a) (B : a≤17) (ab : a<b) (bc : b<c) (cn : c<141)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 141 a b) :
    special a b c=true∨CutOrSingle 141 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 141 data P (tree_support P M) data_size data_wf special rows 17 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof141_17
