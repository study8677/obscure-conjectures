import FastTree235
import FastSignedChunks
import FastCompact235_12_13
import FastCompact235_12_25
import FastCompact235_12_37
import FastCompact235_12_49
import FastCompact235_12_61
import FastCompact235_12_73
import FastCompact235_12_85
import FastCompact235_12_97
import FastCompact235_12_109

namespace A359009.FastProof235_12
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 13 [] ++ (FastCompact235_12_13.dataRows ++ (FastCompact235_12_25.dataRows ++ (FastCompact235_12_37.dataRows ++ (FastCompact235_12_49.dataRows ++ (FastCompact235_12_61.dataRows ++ (FastCompact235_12_73.dataRows ++ (FastCompact235_12_85.dataRows ++ (FastCompact235_12_97.dataRows ++ (FastCompact235_12_109.dataRows ++ (List.replicate 117 []))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 12 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 12 0 (List.replicate 13 [] ++ (FastCompact235_12_13.dataRows ++ (FastCompact235_12_25.dataRows ++ (FastCompact235_12_37.dataRows ++ (FastCompact235_12_49.dataRows ++ (FastCompact235_12_61.dataRows ++ (FastCompact235_12_73.dataRows ++ (FastCompact235_12_85.dataRows ++ (FastCompact235_12_97.dataRows ++ (FastCompact235_12_109.dataRows ++ (List.replicate 117 []))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 12 0 13 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 12 13 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_12_13.valid,FastCompact235_12_13.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 12 25 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_12_25.valid,FastCompact235_12_25.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 12 37 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_12_37.valid,FastCompact235_12_37.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 12 49 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_12_49.valid,FastCompact235_12_49.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 12 61 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_12_61.valid,FastCompact235_12_61.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 12 73 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_12_73.valid,FastCompact235_12_73.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 12 85 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_12_85.valid,FastCompact235_12_85.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 12 97 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_12_97.valid,FastCompact235_12_97.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 12 109 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_12_109.valid,FastCompact235_12_109.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 12 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 12 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 12≤a) (B : a≤12) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 12 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_12
