import FastTree235
import FastSignedChunks
import FastCompact235_25_26
import FastCompact235_25_38
import FastCompact235_25_50
import FastCompact235_25_62
import FastCompact235_25_74
import FastCompact235_25_86
import FastCompact235_25_98
import FastCompact235_25_110

namespace A359009.FastProof235_25
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 26 [] ++ (FastCompact235_25_26.dataRows ++ (FastCompact235_25_38.dataRows ++ (FastCompact235_25_50.dataRows ++ (FastCompact235_25_62.dataRows ++ (FastCompact235_25_74.dataRows ++ (FastCompact235_25_86.dataRows ++ (FastCompact235_25_98.dataRows ++ (FastCompact235_25_110.dataRows ++ (List.replicate 117 [])))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 25 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 25 0 (List.replicate 26 [] ++ (FastCompact235_25_26.dataRows ++ (FastCompact235_25_38.dataRows ++ (FastCompact235_25_50.dataRows ++ (FastCompact235_25_62.dataRows ++ (FastCompact235_25_74.dataRows ++ (FastCompact235_25_86.dataRows ++ (FastCompact235_25_98.dataRows ++ (FastCompact235_25_110.dataRows ++ (List.replicate 117 [])))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 25 0 26 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 25 26 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_25_26.valid,FastCompact235_25_26.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 25 38 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_25_38.valid,FastCompact235_25_38.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 25 50 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_25_50.valid,FastCompact235_25_50.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 25 62 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_25_62.valid,FastCompact235_25_62.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 25 74 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_25_74.valid,FastCompact235_25_74.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 25 86 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_25_86.valid,FastCompact235_25_86.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 25 98 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_25_98.valid,FastCompact235_25_98.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 25 110 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_25_110.valid,FastCompact235_25_110.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 25 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 25 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 25≤a) (B : a≤25) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 25 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_25
