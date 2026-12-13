import FastTree233
import FastBoolChunks
import FastLower233_50_51
import FastLower233_50_88

namespace A359009.FastProof233_50
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices233 FastTree233
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 51 [] ++ (FastLower233_50_51.dataRows ++ (FastLower233_50_88.dataRows ++ (List.replicate 116 [])))]
theorem checked : FastReducedBool.checkBlocks s 233 data special 50 rows=true := by
  change (FastReducedBool.checkRows s 233 data special 50 0 (List.replicate 51 [] ++ (FastLower233_50_51.dataRows ++ (FastLower233_50_88.dataRows ++ (List.replicate 116 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 233 data special 50 0 51 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 233 data special 50 51 _=true
  rw [FastBoolChunks.checkRows_append,FastLower233_50_51.valid,FastLower233_50_51.count,Bool.true_and]
  change FastReducedBool.checkRows s 233 data special 50 88 _=true
  rw [FastBoolChunks.checkRows_append,FastLower233_50_88.valid,FastLower233_50_88.count,Bool.true_and]
  change FastReducedBool.checkRows s 233 data special 50 117 _=true
  exact FastBoolChunks.empty_suffix s 233 data special 50 117 116 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<233,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 50≤a) (B : a≤50) (ab : a<b) (bc : b<c) (cn : c<233)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 233 a b) :
    special a b c=true∨CutOrSingle 233 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 233 data P (tree_support P M) data_size data_wf special rows 50 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof233_50
