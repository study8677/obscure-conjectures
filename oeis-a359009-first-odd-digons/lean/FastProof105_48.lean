import FastTree105
import FastReducedBool

namespace A359009.FastProof105_48
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices105 FastTree105
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(98,202),(99,203),(100,204),(101,205),(102,206),(103,154),(104,154),(105,154)],[(99,203),(100,204),(101,205),(102,206),(103,207),(104,155)],[(100,204),(101,205),(102,206),(103,207)],[(101,205),(102,206)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 105 data special 48 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<105,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 48≤a) (B : a≤48) (ab : a<b) (bc : b<c) (cn : c<105)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 105 a b) :
    special a b c=true∨CutOrSingle 105 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 105 data P (tree_support P M) data_size data_wf special rows 48 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof105_48
