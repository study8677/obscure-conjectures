import FastTree125
import FastReducedQuadratic

namespace A359009.FastProof125_54
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices125 FastTree125
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(111,15983),(112,15986),(113,15987),(114,15988),(115,15989),(116,15990),(117,15991),(118,15992),(119,15930),(120,15930),(122,15930),(124,15930),(125,15930)],[(111,15985),(112,15986),(113,15987),(114,15988),(115,15989),(116,15990),(117,15991),(118,15992),(119,15993),(120,15931),(121,15931),(123,15931),(124,15931)],[(112,15986),(113,15987),(114,15988),(115,15989),(116,15990),(117,15991),(118,15992),(119,15993),(120,15994),(121,15932),(122,15932),(123,15932)],[(113,15987),(114,15988),(115,15989),(116,15990),(117,15991),(118,15992),(119,15993),(120,15994),(121,15995),(122,15933)],[(114,15988),(115,15989),(116,15990),(117,15991),(118,15992),(119,15993),(120,15994),(121,15995)],[(115,15989),(116,15990),(117,15991),(118,15992),(119,15993),(120,15994)],[(116,15990),(117,15991),(118,15992),(119,15993)],[(117,15991),(118,15992)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 125 data special 54 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<125,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 54≤a) (B : a≤54) (ab : a<b) (bc : b<c) (cn : c<125)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 125 a b) :
    special a b c=true∨CutOrSingle 125 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 125 data P (tree_support P M) data_size data_wf special rows 54 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof125_54
