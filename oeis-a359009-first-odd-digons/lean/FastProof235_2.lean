import FastTree235
import FastSignedChunks
import FastCompact235_2_3
import FastCompact235_2_15
import FastCompact235_2_27
import FastCompact235_2_39
import FastCompact235_2_51
import FastCompact235_2_63
import FastCompact235_2_75
import FastCompact235_2_87
import FastCompact235_2_99
import FastCompact235_2_111

namespace A359009.FastProof235_2
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedSigned.Rows := [List.replicate 3 [] ++ (FastCompact235_2_3.dataRows ++ (FastCompact235_2_15.dataRows ++ (FastCompact235_2_27.dataRows ++ (FastCompact235_2_39.dataRows ++ (FastCompact235_2_51.dataRows ++ (FastCompact235_2_63.dataRows ++ (FastCompact235_2_75.dataRows ++ (FastCompact235_2_87.dataRows ++ (FastCompact235_2_99.dataRows ++ (FastCompact235_2_111.dataRows ++ (List.replicate 117 [])))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 2 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 2 0 (List.replicate 3 [] ++ (FastCompact235_2_3.dataRows ++ (FastCompact235_2_15.dataRows ++ (FastCompact235_2_27.dataRows ++ (FastCompact235_2_39.dataRows ++ (FastCompact235_2_51.dataRows ++ (FastCompact235_2_63.dataRows ++ (FastCompact235_2_75.dataRows ++ (FastCompact235_2_87.dataRows ++ (FastCompact235_2_99.dataRows ++ (FastCompact235_2_111.dataRows ++ (List.replicate 117 [])))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 2 0 3 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 2 3 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_2_3.valid,FastCompact235_2_3.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 2 15 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_2_15.valid,FastCompact235_2_15.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 2 27 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_2_27.valid,FastCompact235_2_27.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 2 39 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_2_39.valid,FastCompact235_2_39.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 2 51 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_2_51.valid,FastCompact235_2_51.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 2 63 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_2_63.valid,FastCompact235_2_63.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 2 75 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_2_75.valid,FastCompact235_2_75.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 2 87 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_2_87.valid,FastCompact235_2_87.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 2 99 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_2_99.valid,FastCompact235_2_99.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 2 111 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_2_111.valid,FastCompact235_2_111.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 2 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 2 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 2≤a) (B : a≤2) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 2 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_2
