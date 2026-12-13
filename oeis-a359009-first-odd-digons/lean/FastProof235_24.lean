import FastTree235
import FastSignedChunks
import FastCompact235_24_25
import FastCompact235_24_37
import FastCompact235_24_49
import FastCompact235_24_61
import FastCompact235_24_73
import FastCompact235_24_85
import FastCompact235_24_97
import FastCompact235_24_109

namespace A359009.FastProof235_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 25 [] ++ (FastCompact235_24_25.dataRows ++ (FastCompact235_24_37.dataRows ++ (FastCompact235_24_49.dataRows ++ (FastCompact235_24_61.dataRows ++ (FastCompact235_24_73.dataRows ++ (FastCompact235_24_85.dataRows ++ (FastCompact235_24_97.dataRows ++ (FastCompact235_24_109.dataRows ++ (List.replicate 117 [])))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 24 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 24 0 (List.replicate 25 [] ++ (FastCompact235_24_25.dataRows ++ (FastCompact235_24_37.dataRows ++ (FastCompact235_24_49.dataRows ++ (FastCompact235_24_61.dataRows ++ (FastCompact235_24_73.dataRows ++ (FastCompact235_24_85.dataRows ++ (FastCompact235_24_97.dataRows ++ (FastCompact235_24_109.dataRows ++ (List.replicate 117 [])))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 24 0 25 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 24 25 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_24_25.valid,FastCompact235_24_25.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 24 37 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_24_37.valid,FastCompact235_24_37.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 24 49 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_24_49.valid,FastCompact235_24_49.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 24 61 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_24_61.valid,FastCompact235_24_61.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 24 73 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_24_73.valid,FastCompact235_24_73.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 24 85 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_24_85.valid,FastCompact235_24_85.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 24 97 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_24_97.valid,FastCompact235_24_97.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 24 109 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_24_109.valid,FastCompact235_24_109.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 24 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 24 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 24≤a) (B : a≤24) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 24 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_24
