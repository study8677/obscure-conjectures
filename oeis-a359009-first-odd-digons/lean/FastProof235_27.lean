import FastTree235
import FastSignedChunks
import FastCompact235_27_28
import FastCompact235_27_40
import FastCompact235_27_52
import FastCompact235_27_64
import FastCompact235_27_76
import FastCompact235_27_88
import FastCompact235_27_100
import FastCompact235_27_112

namespace A359009.FastProof235_27
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 28 [] ++ (FastCompact235_27_28.dataRows ++ (FastCompact235_27_40.dataRows ++ (FastCompact235_27_52.dataRows ++ (FastCompact235_27_64.dataRows ++ (FastCompact235_27_76.dataRows ++ (FastCompact235_27_88.dataRows ++ (FastCompact235_27_100.dataRows ++ (FastCompact235_27_112.dataRows ++ (List.replicate 117 [])))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 27 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 27 0 (List.replicate 28 [] ++ (FastCompact235_27_28.dataRows ++ (FastCompact235_27_40.dataRows ++ (FastCompact235_27_52.dataRows ++ (FastCompact235_27_64.dataRows ++ (FastCompact235_27_76.dataRows ++ (FastCompact235_27_88.dataRows ++ (FastCompact235_27_100.dataRows ++ (FastCompact235_27_112.dataRows ++ (List.replicate 117 [])))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 27 0 28 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 27 28 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_27_28.valid,FastCompact235_27_28.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 27 40 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_27_40.valid,FastCompact235_27_40.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 27 52 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_27_52.valid,FastCompact235_27_52.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 27 64 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_27_64.valid,FastCompact235_27_64.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 27 76 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_27_76.valid,FastCompact235_27_76.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 27 88 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_27_88.valid,FastCompact235_27_88.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 27 100 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_27_100.valid,FastCompact235_27_100.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 27 112 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_27_112.valid,FastCompact235_27_112.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 27 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 27 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 27≤a) (B : a≤27) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 27 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_27
