import FastTree235
import FastSignedChunks
import FastCompact235_20_21
import FastCompact235_20_33
import FastCompact235_20_45
import FastCompact235_20_57
import FastCompact235_20_69
import FastCompact235_20_81
import FastCompact235_20_93
import FastCompact235_20_105
import FastCompact235_20_117

namespace A359009.FastProof235_20
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 21 [] ++ (FastCompact235_20_21.dataRows ++ (FastCompact235_20_33.dataRows ++ (FastCompact235_20_45.dataRows ++ (FastCompact235_20_57.dataRows ++ (FastCompact235_20_69.dataRows ++ (FastCompact235_20_81.dataRows ++ (FastCompact235_20_93.dataRows ++ (FastCompact235_20_105.dataRows ++ (FastCompact235_20_117.dataRows ++ (List.replicate 117 []))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 20 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 20 0 (List.replicate 21 [] ++ (FastCompact235_20_21.dataRows ++ (FastCompact235_20_33.dataRows ++ (FastCompact235_20_45.dataRows ++ (FastCompact235_20_57.dataRows ++ (FastCompact235_20_69.dataRows ++ (FastCompact235_20_81.dataRows ++ (FastCompact235_20_93.dataRows ++ (FastCompact235_20_105.dataRows ++ (FastCompact235_20_117.dataRows ++ (List.replicate 117 []))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 20 0 21 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 20 21 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_20_21.valid,FastCompact235_20_21.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 20 33 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_20_33.valid,FastCompact235_20_33.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 20 45 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_20_45.valid,FastCompact235_20_45.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 20 57 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_20_57.valid,FastCompact235_20_57.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 20 69 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_20_69.valid,FastCompact235_20_69.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 20 81 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_20_81.valid,FastCompact235_20_81.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 20 93 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_20_93.valid,FastCompact235_20_93.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 20 105 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_20_105.valid,FastCompact235_20_105.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 20 117 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_20_117.valid,FastCompact235_20_117.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 20 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 20 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 20≤a) (B : a≤20) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 20 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_20
