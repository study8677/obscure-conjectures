import FastTree235
import FastSignedChunks
import FastCompact235_14_15
import FastCompact235_14_27
import FastCompact235_14_39
import FastCompact235_14_51
import FastCompact235_14_63
import FastCompact235_14_75
import FastCompact235_14_87
import FastCompact235_14_99
import FastCompact235_14_111

namespace A359009.FastProof235_14
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 15 [] ++ (FastCompact235_14_15.dataRows ++ (FastCompact235_14_27.dataRows ++ (FastCompact235_14_39.dataRows ++ (FastCompact235_14_51.dataRows ++ (FastCompact235_14_63.dataRows ++ (FastCompact235_14_75.dataRows ++ (FastCompact235_14_87.dataRows ++ (FastCompact235_14_99.dataRows ++ (FastCompact235_14_111.dataRows ++ (List.replicate 117 []))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 14 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 14 0 (List.replicate 15 [] ++ (FastCompact235_14_15.dataRows ++ (FastCompact235_14_27.dataRows ++ (FastCompact235_14_39.dataRows ++ (FastCompact235_14_51.dataRows ++ (FastCompact235_14_63.dataRows ++ (FastCompact235_14_75.dataRows ++ (FastCompact235_14_87.dataRows ++ (FastCompact235_14_99.dataRows ++ (FastCompact235_14_111.dataRows ++ (List.replicate 117 []))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 14 0 15 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 14 15 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_14_15.valid,FastCompact235_14_15.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 14 27 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_14_27.valid,FastCompact235_14_27.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 14 39 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_14_39.valid,FastCompact235_14_39.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 14 51 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_14_51.valid,FastCompact235_14_51.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 14 63 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_14_63.valid,FastCompact235_14_63.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 14 75 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_14_75.valid,FastCompact235_14_75.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 14 87 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_14_87.valid,FastCompact235_14_87.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 14 99 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_14_99.valid,FastCompact235_14_99.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 14 111 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_14_111.valid,FastCompact235_14_111.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 14 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 14 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 14≤a) (B : a≤14) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 14 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_14
