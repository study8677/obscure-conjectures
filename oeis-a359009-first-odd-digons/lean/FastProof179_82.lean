import FastTree179
import FastReducedQuadratic

namespace A359009.FastProof179_82
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices179 FastTree179
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(166,32564),(167,32565),(168,32566),(169,32567),(170,32568),(171,32569),(172,32570),(173,32571),(174,32482),(175,32482),(177,32482),(178,32482),(179,32482)],[(167,32565),(168,32566),(169,32567),(170,32568),(171,32569),(172,32570),(173,32571),(174,32572),(175,32483),(176,32483),(177,32483),(178,32483)],[(168,32566),(169,32567),(170,32568),(171,32569),(172,32570),(173,32571),(174,32572),(175,32573),(176,32484),(177,32484)],[(169,32567),(170,32568),(171,32569),(172,32570),(173,32571),(174,32572),(175,32573),(176,32574)],[(170,32568),(171,32569),(172,32570),(173,32571),(174,32572),(175,32573)],[(171,32569),(172,32570),(173,32571),(174,32572)],[(172,32570),(173,32571)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 179 data special 82 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<179,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 82≤a) (B : a≤82) (ab : a<b) (bc : b<c) (cn : c<179)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 179 a b) :
    special a b c=true∨CutOrSingle 179 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 179 data P (tree_support P M) data_size data_wf special rows 82 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof179_82
