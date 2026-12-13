import FastTree235
import FastSignedChunks
import FastCompact235_9_10
import FastCompact235_9_22
import FastCompact235_9_34
import FastCompact235_9_46
import FastCompact235_9_58
import FastCompact235_9_70
import FastCompact235_9_82
import FastCompact235_9_94
import FastCompact235_9_106

namespace A359009.FastProof235_9
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedSigned.Rows := [List.replicate 10 [] ++ (FastCompact235_9_10.dataRows ++ (FastCompact235_9_22.dataRows ++ (FastCompact235_9_34.dataRows ++ (FastCompact235_9_46.dataRows ++ (FastCompact235_9_58.dataRows ++ (FastCompact235_9_70.dataRows ++ (FastCompact235_9_82.dataRows ++ (FastCompact235_9_94.dataRows ++ (FastCompact235_9_106.dataRows ++ (List.replicate 117 []))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 9 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 9 0 (List.replicate 10 [] ++ (FastCompact235_9_10.dataRows ++ (FastCompact235_9_22.dataRows ++ (FastCompact235_9_34.dataRows ++ (FastCompact235_9_46.dataRows ++ (FastCompact235_9_58.dataRows ++ (FastCompact235_9_70.dataRows ++ (FastCompact235_9_82.dataRows ++ (FastCompact235_9_94.dataRows ++ (FastCompact235_9_106.dataRows ++ (List.replicate 117 []))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 9 0 10 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 9 10 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_9_10.valid,FastCompact235_9_10.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 9 22 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_9_22.valid,FastCompact235_9_22.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 9 34 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_9_34.valid,FastCompact235_9_34.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 9 46 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_9_46.valid,FastCompact235_9_46.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 9 58 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_9_58.valid,FastCompact235_9_58.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 9 70 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_9_70.valid,FastCompact235_9_70.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 9 82 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_9_82.valid,FastCompact235_9_82.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 9 94 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_9_94.valid,FastCompact235_9_94.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 9 106 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_9_106.valid,FastCompact235_9_106.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 9 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 9 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 9≤a) (B : a≤9) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 9 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_9
