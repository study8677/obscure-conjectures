import FastTree177
import FastReducedQuadratic

namespace A359009.FastProof177_81
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices177 FastTree177
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(164,31846),(165,31847),(166,31848),(167,31849),(168,31850),(169,31851),(170,31852),(171,31853),(172,31765),(173,31765),(175,31765),(176,31765),(177,31765)],[(165,31847),(166,31848),(167,31849),(168,31850),(169,31851),(170,31852),(171,31853),(172,31854),(173,31766),(174,31766),(175,31766),(176,31766)],[(166,31848),(167,31849),(168,31850),(169,31851),(170,31852),(171,31853),(172,31854),(173,31855),(174,31767),(175,31767)],[(167,31849),(168,31850),(169,31851),(170,31852),(171,31853),(172,31854),(173,31855),(174,31856)],[(168,31850),(169,31851),(170,31852),(171,31853),(172,31854),(173,31855)],[(169,31851),(170,31852),(171,31853),(172,31854)],[(170,31852),(171,31853)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 177 data special 81 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<177,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 81≤a) (B : a≤81) (ab : a<b) (bc : b<c) (cn : c<177)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 177 a b) :
    special a b c=true∨CutOrSingle 177 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 177 data P (tree_support P M) data_size data_wf special rows 81 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof177_81
