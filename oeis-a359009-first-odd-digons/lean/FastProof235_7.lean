import FastTree235
import FastSignedChunks
import FastCompact235_7_8
import FastCompact235_7_20
import FastCompact235_7_32
import FastCompact235_7_44
import FastCompact235_7_56
import FastCompact235_7_68
import FastCompact235_7_80
import FastCompact235_7_92
import FastCompact235_7_104
import FastCompact235_7_116

namespace A359009.FastProof235_7
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedSigned.Rows := [List.replicate 8 [] ++ (FastCompact235_7_8.dataRows ++ (FastCompact235_7_20.dataRows ++ (FastCompact235_7_32.dataRows ++ (FastCompact235_7_44.dataRows ++ (FastCompact235_7_56.dataRows ++ (FastCompact235_7_68.dataRows ++ (FastCompact235_7_80.dataRows ++ (FastCompact235_7_92.dataRows ++ (FastCompact235_7_104.dataRows ++ (FastCompact235_7_116.dataRows ++ (List.replicate 117 [])))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 7 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 7 0 (List.replicate 8 [] ++ (FastCompact235_7_8.dataRows ++ (FastCompact235_7_20.dataRows ++ (FastCompact235_7_32.dataRows ++ (FastCompact235_7_44.dataRows ++ (FastCompact235_7_56.dataRows ++ (FastCompact235_7_68.dataRows ++ (FastCompact235_7_80.dataRows ++ (FastCompact235_7_92.dataRows ++ (FastCompact235_7_104.dataRows ++ (FastCompact235_7_116.dataRows ++ (List.replicate 117 [])))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 7 0 8 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 7 8 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_7_8.valid,FastCompact235_7_8.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 7 20 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_7_20.valid,FastCompact235_7_20.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 7 32 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_7_32.valid,FastCompact235_7_32.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 7 44 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_7_44.valid,FastCompact235_7_44.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 7 56 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_7_56.valid,FastCompact235_7_56.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 7 68 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_7_68.valid,FastCompact235_7_68.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 7 80 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_7_80.valid,FastCompact235_7_80.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 7 92 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_7_92.valid,FastCompact235_7_92.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 7 104 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_7_104.valid,FastCompact235_7_104.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 7 116 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_7_116.valid,FastCompact235_7_116.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 7 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 7 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 7≤a) (B : a≤7) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 7 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_7
