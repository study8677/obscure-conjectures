import FastSlice235_35_0
import FastSlice235_35_24
import FastSlice235_35_48
import FastSlice235_35_72
import FastSlice235_35_96
import FastSlice235_35_120
import FastSlice235_35_144
import FastSlice235_35_168
import FastSlice235_35_192
import FastSlice235_35_216

namespace A359009.FastProof235_35
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReduced.Rows := [FastSlice235_35_0.dataRows ++ (FastSlice235_35_24.dataRows ++ (FastSlice235_35_48.dataRows ++ (FastSlice235_35_72.dataRows ++ (FastSlice235_35_96.dataRows ++ (FastSlice235_35_120.dataRows ++ (FastSlice235_35_144.dataRows ++ (FastSlice235_35_168.dataRows ++ (FastSlice235_35_192.dataRows ++ (FastSlice235_35_216.dataRows ++ ([]))))))))))]
theorem checked : FastReduced.checkBlocks s 235 data special 35 rows=true := by
  change (FastReduced.checkRows s 235 data special 35 0 (FastSlice235_35_0.dataRows ++ (FastSlice235_35_24.dataRows ++ (FastSlice235_35_48.dataRows ++ (FastSlice235_35_72.dataRows ++ (FastSlice235_35_96.dataRows ++ (FastSlice235_35_120.dataRows ++ (FastSlice235_35_144.dataRows ++ (FastSlice235_35_168.dataRows ++ (FastSlice235_35_192.dataRows ++ (FastSlice235_35_216.dataRows ++ ([]))))))))))) && true)=true
  rw [Bool.and_true]
  rw [FastReducedChunks.checkRows_append,FastSlice235_35_0.valid,FastSlice235_35_0.count,Bool.true_and]
  change FastReduced.checkRows s 235 data special 35 24 _=true
  rw [FastReducedChunks.checkRows_append,FastSlice235_35_24.valid,FastSlice235_35_24.count,Bool.true_and]
  change FastReduced.checkRows s 235 data special 35 48 _=true
  rw [FastReducedChunks.checkRows_append,FastSlice235_35_48.valid,FastSlice235_35_48.count,Bool.true_and]
  change FastReduced.checkRows s 235 data special 35 72 _=true
  rw [FastReducedChunks.checkRows_append,FastSlice235_35_72.valid,FastSlice235_35_72.count,Bool.true_and]
  change FastReduced.checkRows s 235 data special 35 96 _=true
  rw [FastReducedChunks.checkRows_append,FastSlice235_35_96.valid,FastSlice235_35_96.count,Bool.true_and]
  change FastReduced.checkRows s 235 data special 35 120 _=true
  rw [FastReducedChunks.checkRows_append,FastSlice235_35_120.valid,FastSlice235_35_120.count,Bool.true_and]
  change FastReduced.checkRows s 235 data special 35 144 _=true
  rw [FastReducedChunks.checkRows_append,FastSlice235_35_144.valid,FastSlice235_35_144.count,Bool.true_and]
  change FastReduced.checkRows s 235 data special 35 168 _=true
  rw [FastReducedChunks.checkRows_append,FastSlice235_35_168.valid,FastSlice235_35_168.count,Bool.true_and]
  change FastReduced.checkRows s 235 data special 35 192 _=true
  rw [FastReducedChunks.checkRows_append,FastSlice235_35_192.valid,FastSlice235_35_192.count,Bool.true_and]
  change FastReduced.checkRows s 235 data special 35 216 _=true
  rw [FastReducedChunks.checkRows_append,FastSlice235_35_216.valid,FastSlice235_35_216.count,Bool.true_and]
  change FastReduced.checkRows s 235 data special 35 235 _=true
  rfl

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 35≤a) (B : a≤35) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReduced.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 35 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_35
