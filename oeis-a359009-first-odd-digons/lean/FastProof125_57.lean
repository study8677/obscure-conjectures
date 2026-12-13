import FastTree125
import FastReducedQuadratic

namespace A359009.FastProof125_57
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices125 FastTree125
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(116,15990),(117,15991),(118,15992),(119,15993),(120,15994),(121,15995),(122,15933),(123,15933),(124,15933),(125,15933)],[(117,15991),(118,15992),(119,15993),(120,15994),(121,15995),(122,15996),(123,15934),(124,15934)],[(118,15992),(119,15993),(120,15994),(121,15995),(122,15996),(123,15997)],[(119,15993),(120,15994),(121,15995),(122,15996)],[(120,15994),(121,15995)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 125 data special 57 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<125,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 57≤a) (B : a≤57) (ab : a<b) (bc : b<c) (cn : c<125)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 125 a b) :
    special a b c=true∨CutOrSingle 125 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 125 data P (tree_support P M) data_size data_wf special rows 57 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof125_57
