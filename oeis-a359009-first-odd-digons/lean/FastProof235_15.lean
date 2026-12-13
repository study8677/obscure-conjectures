import FastTree235
import FastSignedChunks
import FastCompact235_15_16
import FastCompact235_15_28
import FastCompact235_15_40
import FastCompact235_15_52
import FastCompact235_15_64
import FastCompact235_15_76
import FastCompact235_15_88
import FastCompact235_15_100
import FastCompact235_15_112

namespace A359009.FastProof235_15
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 16 [] ++ (FastCompact235_15_16.dataRows ++ (FastCompact235_15_28.dataRows ++ (FastCompact235_15_40.dataRows ++ (FastCompact235_15_52.dataRows ++ (FastCompact235_15_64.dataRows ++ (FastCompact235_15_76.dataRows ++ (FastCompact235_15_88.dataRows ++ (FastCompact235_15_100.dataRows ++ (FastCompact235_15_112.dataRows ++ (List.replicate 117 []))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 15 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 15 0 (List.replicate 16 [] ++ (FastCompact235_15_16.dataRows ++ (FastCompact235_15_28.dataRows ++ (FastCompact235_15_40.dataRows ++ (FastCompact235_15_52.dataRows ++ (FastCompact235_15_64.dataRows ++ (FastCompact235_15_76.dataRows ++ (FastCompact235_15_88.dataRows ++ (FastCompact235_15_100.dataRows ++ (FastCompact235_15_112.dataRows ++ (List.replicate 117 []))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 15 0 16 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 15 16 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_15_16.valid,FastCompact235_15_16.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 15 28 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_15_28.valid,FastCompact235_15_28.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 15 40 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_15_40.valid,FastCompact235_15_40.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 15 52 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_15_52.valid,FastCompact235_15_52.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 15 64 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_15_64.valid,FastCompact235_15_64.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 15 76 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_15_76.valid,FastCompact235_15_76.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 15 88 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_15_88.valid,FastCompact235_15_88.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 15 100 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_15_100.valid,FastCompact235_15_100.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 15 112 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_15_112.valid,FastCompact235_15_112.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 15 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 15 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 15≤a) (B : a≤15) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 15 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_15
