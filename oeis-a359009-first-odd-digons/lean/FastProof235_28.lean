import FastTree235
import FastSignedChunks
import FastCompact235_28_29
import FastCompact235_28_41
import FastCompact235_28_53
import FastCompact235_28_65
import FastCompact235_28_77
import FastCompact235_28_89
import FastCompact235_28_101
import FastCompact235_28_113

namespace A359009.FastProof235_28
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 29 [] ++ (FastCompact235_28_29.dataRows ++ (FastCompact235_28_41.dataRows ++ (FastCompact235_28_53.dataRows ++ (FastCompact235_28_65.dataRows ++ (FastCompact235_28_77.dataRows ++ (FastCompact235_28_89.dataRows ++ (FastCompact235_28_101.dataRows ++ (FastCompact235_28_113.dataRows ++ (List.replicate 117 [])))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 28 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 28 0 (List.replicate 29 [] ++ (FastCompact235_28_29.dataRows ++ (FastCompact235_28_41.dataRows ++ (FastCompact235_28_53.dataRows ++ (FastCompact235_28_65.dataRows ++ (FastCompact235_28_77.dataRows ++ (FastCompact235_28_89.dataRows ++ (FastCompact235_28_101.dataRows ++ (FastCompact235_28_113.dataRows ++ (List.replicate 117 [])))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 28 0 29 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 28 29 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_28_29.valid,FastCompact235_28_29.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 28 41 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_28_41.valid,FastCompact235_28_41.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 28 53 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_28_53.valid,FastCompact235_28_53.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 28 65 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_28_65.valid,FastCompact235_28_65.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 28 77 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_28_77.valid,FastCompact235_28_77.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 28 89 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_28_89.valid,FastCompact235_28_89.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 28 101 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_28_101.valid,FastCompact235_28_101.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 28 113 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_28_113.valid,FastCompact235_28_113.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 28 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 28 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 28≤a) (B : a≤28) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 28 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_28
