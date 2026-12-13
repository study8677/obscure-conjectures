import FastTree235
import FastSignedChunks
import FastCompact235_19_20
import FastCompact235_19_32
import FastCompact235_19_44
import FastCompact235_19_56
import FastCompact235_19_68
import FastCompact235_19_80
import FastCompact235_19_92
import FastCompact235_19_104
import FastCompact235_19_116

namespace A359009.FastProof235_19
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedSigned.Rows := [List.replicate 20 [] ++ (FastCompact235_19_20.dataRows ++ (FastCompact235_19_32.dataRows ++ (FastCompact235_19_44.dataRows ++ (FastCompact235_19_56.dataRows ++ (FastCompact235_19_68.dataRows ++ (FastCompact235_19_80.dataRows ++ (FastCompact235_19_92.dataRows ++ (FastCompact235_19_104.dataRows ++ (FastCompact235_19_116.dataRows ++ (List.replicate 117 []))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 19 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 19 0 (List.replicate 20 [] ++ (FastCompact235_19_20.dataRows ++ (FastCompact235_19_32.dataRows ++ (FastCompact235_19_44.dataRows ++ (FastCompact235_19_56.dataRows ++ (FastCompact235_19_68.dataRows ++ (FastCompact235_19_80.dataRows ++ (FastCompact235_19_92.dataRows ++ (FastCompact235_19_104.dataRows ++ (FastCompact235_19_116.dataRows ++ (List.replicate 117 []))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 19 0 20 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 19 20 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_19_20.valid,FastCompact235_19_20.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 19 32 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_19_32.valid,FastCompact235_19_32.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 19 44 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_19_44.valid,FastCompact235_19_44.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 19 56 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_19_56.valid,FastCompact235_19_56.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 19 68 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_19_68.valid,FastCompact235_19_68.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 19 80 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_19_80.valid,FastCompact235_19_80.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 19 92 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_19_92.valid,FastCompact235_19_92.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 19 104 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_19_104.valid,FastCompact235_19_104.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 19 116 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_19_116.valid,FastCompact235_19_116.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 19 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 19 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 19≤a) (B : a≤19) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 19 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_19
