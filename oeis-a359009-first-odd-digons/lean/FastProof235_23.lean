import FastTree235
import FastSignedChunks
import FastCompact235_23_24
import FastCompact235_23_36
import FastCompact235_23_48
import FastCompact235_23_60
import FastCompact235_23_72
import FastCompact235_23_84
import FastCompact235_23_96
import FastCompact235_23_108

namespace A359009.FastProof235_23
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 24 [] ++ (FastCompact235_23_24.dataRows ++ (FastCompact235_23_36.dataRows ++ (FastCompact235_23_48.dataRows ++ (FastCompact235_23_60.dataRows ++ (FastCompact235_23_72.dataRows ++ (FastCompact235_23_84.dataRows ++ (FastCompact235_23_96.dataRows ++ (FastCompact235_23_108.dataRows ++ (List.replicate 117 [])))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 23 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 23 0 (List.replicate 24 [] ++ (FastCompact235_23_24.dataRows ++ (FastCompact235_23_36.dataRows ++ (FastCompact235_23_48.dataRows ++ (FastCompact235_23_60.dataRows ++ (FastCompact235_23_72.dataRows ++ (FastCompact235_23_84.dataRows ++ (FastCompact235_23_96.dataRows ++ (FastCompact235_23_108.dataRows ++ (List.replicate 117 [])))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 23 0 24 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 23 24 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_23_24.valid,FastCompact235_23_24.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 23 36 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_23_36.valid,FastCompact235_23_36.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 23 48 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_23_48.valid,FastCompact235_23_48.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 23 60 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_23_60.valid,FastCompact235_23_60.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 23 72 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_23_72.valid,FastCompact235_23_72.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 23 84 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_23_84.valid,FastCompact235_23_84.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 23 96 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_23_96.valid,FastCompact235_23_96.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 23 108 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_23_108.valid,FastCompact235_23_108.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 23 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 23 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 23≤a) (B : a≤23) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 23 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_23
