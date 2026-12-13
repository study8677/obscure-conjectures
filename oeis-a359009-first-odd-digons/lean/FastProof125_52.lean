import FastTree125
import FastReducedQuadratic

namespace A359009.FastProof125_52
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices125 FastTree125
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(107,15980),(109,15979),(111,15978),(112,15986),(113,15987),(114,15988),(115,15989),(116,15990),(117,15928),(118,15928),(120,15928),(122,15928),(124,15928),(125,15928)],[(108,15981),(110,15979),(112,15979),(113,15987),(114,15988),(115,15989),(116,15990),(117,15991),(118,15929),(119,15929),(121,15928),(123,15928),(124,15929)],[(109,15981),(111,15980),(113,15980),(114,15988),(115,15989),(116,15990),(117,15991),(118,15992),(119,15930),(120,15930),(122,15929),(123,15930)],[(110,15981),(112,15981),(114,15981),(115,15989),(116,15990),(117,15991),(118,15992),(119,15993),(120,15931),(121,15931),(122,15931)],[(111,15983),(113,15983),(114,15988),(115,15989),(116,15990),(117,15991),(118,15992),(119,15993),(120,15994),(121,15932)],[(112,15984),(114,15984),(115,15989),(116,15990),(117,15991),(118,15992),(119,15993),(120,15994)],[(113,15985),(114,15988),(115,15989),(116,15990),(117,15991),(118,15992),(119,15993)],[(113,15987),(114,15988),(115,15989),(116,15990),(117,15991),(118,15992)],[(114,15988),(115,15989),(116,15990),(117,15991)],[(115,15989),(116,15990)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 125 data special 52 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<125,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 52≤a) (B : a≤52) (ab : a<b) (bc : b<c) (cn : c<125)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 125 a b) :
    special a b c=true∨CutOrSingle 125 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 125 data P (tree_support P M) data_size data_wf special rows 52 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof125_52
