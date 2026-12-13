import FastTree233
import FastBoolChunks
import FastLower233_5_6
import FastLower233_5_14
import FastLower233_5_41

namespace A359009.FastProof233_5
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices233 FastTree233
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 6 [] ++ (FastLower233_5_6.dataRows ++ (FastLower233_5_14.dataRows ++ (FastLower233_5_41.dataRows ++ (List.replicate 116 []))))]
theorem checked : FastReducedBool.checkBlocks s 233 data special 5 rows=true := by
  change (FastReducedBool.checkRows s 233 data special 5 0 (List.replicate 6 [] ++ (FastLower233_5_6.dataRows ++ (FastLower233_5_14.dataRows ++ (FastLower233_5_41.dataRows ++ (List.replicate 116 []))))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 233 data special 5 0 6 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 233 data special 5 6 _=true
  rw [FastBoolChunks.checkRows_append,FastLower233_5_6.valid,FastLower233_5_6.count,Bool.true_and]
  change FastReducedBool.checkRows s 233 data special 5 14 _=true
  rw [FastBoolChunks.checkRows_append,FastLower233_5_14.valid,FastLower233_5_14.count,Bool.true_and]
  change FastReducedBool.checkRows s 233 data special 5 41 _=true
  rw [FastBoolChunks.checkRows_append,FastLower233_5_41.valid,FastLower233_5_41.count,Bool.true_and]
  change FastReducedBool.checkRows s 233 data special 5 117 _=true
  exact FastBoolChunks.empty_suffix s 233 data special 5 117 116 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<233,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 5≤a) (B : a≤5) (ab : a<b) (bc : b<c) (cn : c<233)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 233 a b) :
    special a b c=true∨CutOrSingle 233 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 233 data P (tree_support P M) data_size data_wf special rows 5 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof233_5
