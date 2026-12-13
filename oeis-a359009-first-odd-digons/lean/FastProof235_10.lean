import FastTree235
import FastSignedChunks
import FastCompact235_10_11
import FastCompact235_10_23
import FastCompact235_10_35
import FastCompact235_10_47
import FastCompact235_10_59
import FastCompact235_10_71
import FastCompact235_10_83
import FastCompact235_10_95
import FastCompact235_10_107

namespace A359009.FastProof235_10
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 11 [] ++ (FastCompact235_10_11.dataRows ++ (FastCompact235_10_23.dataRows ++ (FastCompact235_10_35.dataRows ++ (FastCompact235_10_47.dataRows ++ (FastCompact235_10_59.dataRows ++ (FastCompact235_10_71.dataRows ++ (FastCompact235_10_83.dataRows ++ (FastCompact235_10_95.dataRows ++ (FastCompact235_10_107.dataRows ++ (List.replicate 117 []))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 10 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 10 0 (List.replicate 11 [] ++ (FastCompact235_10_11.dataRows ++ (FastCompact235_10_23.dataRows ++ (FastCompact235_10_35.dataRows ++ (FastCompact235_10_47.dataRows ++ (FastCompact235_10_59.dataRows ++ (FastCompact235_10_71.dataRows ++ (FastCompact235_10_83.dataRows ++ (FastCompact235_10_95.dataRows ++ (FastCompact235_10_107.dataRows ++ (List.replicate 117 []))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 10 0 11 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 10 11 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_10_11.valid,FastCompact235_10_11.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 10 23 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_10_23.valid,FastCompact235_10_23.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 10 35 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_10_35.valid,FastCompact235_10_35.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 10 47 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_10_47.valid,FastCompact235_10_47.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 10 59 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_10_59.valid,FastCompact235_10_59.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 10 71 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_10_71.valid,FastCompact235_10_71.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 10 83 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_10_83.valid,FastCompact235_10_83.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 10 95 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_10_95.valid,FastCompact235_10_95.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 10 107 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_10_107.valid,FastCompact235_10_107.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 10 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 10 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 10≤a) (B : a≤10) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 10 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_10
