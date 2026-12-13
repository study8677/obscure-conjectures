import FastSignedSlice235_30_0
import FastSignedSlice235_30_12
import FastSignedSlice235_30_24
import FastSignedSlice235_30_36
import FastSignedSlice235_30_48
import FastSignedSlice235_30_60
import FastSignedSlice235_30_72
import FastSignedSlice235_30_84
import FastSignedSlice235_30_96
import FastSignedSlice235_30_108
import FastSignedSlice235_30_120
import FastSignedSlice235_30_132
import FastSignedSlice235_30_144
import FastSignedSlice235_30_156
import FastSignedSlice235_30_168
import FastSignedSlice235_30_180
import FastSignedSlice235_30_192
import FastSignedSlice235_30_204
import FastSignedSlice235_30_216
import FastSignedSlice235_30_228

namespace A359009.FastProof235_30
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [FastSignedSlice235_30_0.dataRows ++ (FastSignedSlice235_30_12.dataRows ++ (FastSignedSlice235_30_24.dataRows ++ (FastSignedSlice235_30_36.dataRows ++ (FastSignedSlice235_30_48.dataRows ++ (FastSignedSlice235_30_60.dataRows ++ (FastSignedSlice235_30_72.dataRows ++ (FastSignedSlice235_30_84.dataRows ++ (FastSignedSlice235_30_96.dataRows ++ (FastSignedSlice235_30_108.dataRows ++ (FastSignedSlice235_30_120.dataRows ++ (FastSignedSlice235_30_132.dataRows ++ (FastSignedSlice235_30_144.dataRows ++ (FastSignedSlice235_30_156.dataRows ++ (FastSignedSlice235_30_168.dataRows ++ (FastSignedSlice235_30_180.dataRows ++ (FastSignedSlice235_30_192.dataRows ++ (FastSignedSlice235_30_204.dataRows ++ (FastSignedSlice235_30_216.dataRows ++ (FastSignedSlice235_30_228.dataRows ++ ([]))))))))))))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 30 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 30 0 (FastSignedSlice235_30_0.dataRows ++ (FastSignedSlice235_30_12.dataRows ++ (FastSignedSlice235_30_24.dataRows ++ (FastSignedSlice235_30_36.dataRows ++ (FastSignedSlice235_30_48.dataRows ++ (FastSignedSlice235_30_60.dataRows ++ (FastSignedSlice235_30_72.dataRows ++ (FastSignedSlice235_30_84.dataRows ++ (FastSignedSlice235_30_96.dataRows ++ (FastSignedSlice235_30_108.dataRows ++ (FastSignedSlice235_30_120.dataRows ++ (FastSignedSlice235_30_132.dataRows ++ (FastSignedSlice235_30_144.dataRows ++ (FastSignedSlice235_30_156.dataRows ++ (FastSignedSlice235_30_168.dataRows ++ (FastSignedSlice235_30_180.dataRows ++ (FastSignedSlice235_30_192.dataRows ++ (FastSignedSlice235_30_204.dataRows ++ (FastSignedSlice235_30_216.dataRows ++ (FastSignedSlice235_30_228.dataRows ++ ([]))))))))))))))))))))) && true)=true
  rw [Bool.and_true]
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_0.valid,FastSignedSlice235_30_0.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 12 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_12.valid,FastSignedSlice235_30_12.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 24 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_24.valid,FastSignedSlice235_30_24.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 36 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_36.valid,FastSignedSlice235_30_36.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 48 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_48.valid,FastSignedSlice235_30_48.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 60 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_60.valid,FastSignedSlice235_30_60.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 72 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_72.valid,FastSignedSlice235_30_72.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 84 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_84.valid,FastSignedSlice235_30_84.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 96 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_96.valid,FastSignedSlice235_30_96.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 108 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_108.valid,FastSignedSlice235_30_108.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 120 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_120.valid,FastSignedSlice235_30_120.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 132 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_132.valid,FastSignedSlice235_30_132.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 144 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_144.valid,FastSignedSlice235_30_144.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 156 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_156.valid,FastSignedSlice235_30_156.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 168 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_168.valid,FastSignedSlice235_30_168.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 180 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_180.valid,FastSignedSlice235_30_180.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 192 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_192.valid,FastSignedSlice235_30_192.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 204 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_204.valid,FastSignedSlice235_30_204.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 216 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_216.valid,FastSignedSlice235_30_216.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 228 _=true
  rw [FastSignedChunks.checkRows_append,FastSignedSlice235_30_228.valid,FastSignedSlice235_30_228.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 30 235 _=true
  rfl

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 30≤a) (B : a≤30) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 30 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_30
