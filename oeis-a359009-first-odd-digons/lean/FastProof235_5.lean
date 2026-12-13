import FastTree235
import FastSignedChunks
import FastCompact235_5_6
import FastCompact235_5_18
import FastCompact235_5_30
import FastCompact235_5_42
import FastCompact235_5_54
import FastCompact235_5_66
import FastCompact235_5_78
import FastCompact235_5_90
import FastCompact235_5_102
import FastCompact235_5_114

namespace A359009.FastProof235_5
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedSigned.Rows := [List.replicate 6 [] ++ (FastCompact235_5_6.dataRows ++ (FastCompact235_5_18.dataRows ++ (FastCompact235_5_30.dataRows ++ (FastCompact235_5_42.dataRows ++ (FastCompact235_5_54.dataRows ++ (FastCompact235_5_66.dataRows ++ (FastCompact235_5_78.dataRows ++ (FastCompact235_5_90.dataRows ++ (FastCompact235_5_102.dataRows ++ (FastCompact235_5_114.dataRows ++ (List.replicate 117 [])))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 5 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 5 0 (List.replicate 6 [] ++ (FastCompact235_5_6.dataRows ++ (FastCompact235_5_18.dataRows ++ (FastCompact235_5_30.dataRows ++ (FastCompact235_5_42.dataRows ++ (FastCompact235_5_54.dataRows ++ (FastCompact235_5_66.dataRows ++ (FastCompact235_5_78.dataRows ++ (FastCompact235_5_90.dataRows ++ (FastCompact235_5_102.dataRows ++ (FastCompact235_5_114.dataRows ++ (List.replicate 117 [])))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 5 0 6 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 5 6 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_5_6.valid,FastCompact235_5_6.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 5 18 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_5_18.valid,FastCompact235_5_18.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 5 30 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_5_30.valid,FastCompact235_5_30.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 5 42 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_5_42.valid,FastCompact235_5_42.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 5 54 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_5_54.valid,FastCompact235_5_54.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 5 66 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_5_66.valid,FastCompact235_5_66.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 5 78 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_5_78.valid,FastCompact235_5_78.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 5 90 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_5_90.valid,FastCompact235_5_90.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 5 102 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_5_102.valid,FastCompact235_5_102.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 5 114 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_5_114.valid,FastCompact235_5_114.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 5 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 5 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 5≤a) (B : a≤5) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 5 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_5
