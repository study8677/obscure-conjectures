import FastTree233
import FastBoolChunks
import FastLower233_53_54
import FastLower233_53_100

namespace A359009.FastProof233_53
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices233 FastTree233
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 54 [] ++ (FastLower233_53_54.dataRows ++ (FastLower233_53_100.dataRows ++ (List.replicate 116 [])))]
theorem checked : FastReducedBool.checkBlocks s 233 data special 53 rows=true := by
  change (FastReducedBool.checkRows s 233 data special 53 0 (List.replicate 54 [] ++ (FastLower233_53_54.dataRows ++ (FastLower233_53_100.dataRows ++ (List.replicate 116 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 233 data special 53 0 54 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 233 data special 53 54 _=true
  rw [FastBoolChunks.checkRows_append,FastLower233_53_54.valid,FastLower233_53_54.count,Bool.true_and]
  change FastReducedBool.checkRows s 233 data special 53 100 _=true
  rw [FastBoolChunks.checkRows_append,FastLower233_53_100.valid,FastLower233_53_100.count,Bool.true_and]
  change FastReducedBool.checkRows s 233 data special 53 117 _=true
  exact FastBoolChunks.empty_suffix s 233 data special 53 117 116 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<233,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 53≤a) (B : a≤53) (ab : a<b) (bc : b<c) (cn : c<233)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 233 a b) :
    special a b c=true∨CutOrSingle 233 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 233 data P (tree_support P M) data_size data_wf special rows 53 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof233_53
