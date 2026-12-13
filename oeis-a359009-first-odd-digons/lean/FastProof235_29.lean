import FastTree235
import FastSignedChunks
import FastCompact235_29_30
import FastCompact235_29_42
import FastCompact235_29_54
import FastCompact235_29_66
import FastCompact235_29_78
import FastCompact235_29_90
import FastCompact235_29_102
import FastCompact235_29_114

namespace A359009.FastProof235_29
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 30 [] ++ (FastCompact235_29_30.dataRows ++ (FastCompact235_29_42.dataRows ++ (FastCompact235_29_54.dataRows ++ (FastCompact235_29_66.dataRows ++ (FastCompact235_29_78.dataRows ++ (FastCompact235_29_90.dataRows ++ (FastCompact235_29_102.dataRows ++ (FastCompact235_29_114.dataRows ++ (List.replicate 117 [])))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 29 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 29 0 (List.replicate 30 [] ++ (FastCompact235_29_30.dataRows ++ (FastCompact235_29_42.dataRows ++ (FastCompact235_29_54.dataRows ++ (FastCompact235_29_66.dataRows ++ (FastCompact235_29_78.dataRows ++ (FastCompact235_29_90.dataRows ++ (FastCompact235_29_102.dataRows ++ (FastCompact235_29_114.dataRows ++ (List.replicate 117 [])))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 29 0 30 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 29 30 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_29_30.valid,FastCompact235_29_30.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 29 42 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_29_42.valid,FastCompact235_29_42.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 29 54 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_29_54.valid,FastCompact235_29_54.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 29 66 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_29_66.valid,FastCompact235_29_66.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 29 78 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_29_78.valid,FastCompact235_29_78.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 29 90 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_29_90.valid,FastCompact235_29_90.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 29 102 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_29_102.valid,FastCompact235_29_102.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 29 114 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_29_114.valid,FastCompact235_29_114.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 29 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 29 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 29≤a) (B : a≤29) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 29 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_29
