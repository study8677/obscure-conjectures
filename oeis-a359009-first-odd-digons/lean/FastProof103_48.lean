import FastTree103
import FastReducedFactored

namespace A359009.FastProof103_48
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices103 FastTree103
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(98,200),(99,201),(100,202),(101,203),(102,152),(103,152)],[(99,201),(100,202),(101,203),(102,204)],[(100,202),(101,203)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 103 data special 48 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<103,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 48≤a) (B : a≤48) (ab : a<b) (bc : b<c) (cn : c<103)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 103 a b) :
    special a b c=true∨CutOrSingle 103 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 103 data P (tree_support P M) data_size data_wf special rows 48 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof103_48
