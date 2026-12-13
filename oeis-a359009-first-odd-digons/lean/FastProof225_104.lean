import FastTree225
import FastReducedQuadratic

namespace A359009.FastProof225_104
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices225 FastTree225
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(210,51284),(211,51285),(212,51286),(213,51287),(214,51288),(215,51289),(216,51290),(217,51291),(218,51292),(219,51180),(220,51180),(222,51180),(224,51180),(225,51180)],[(211,51285),(212,51286),(213,51287),(214,51288),(215,51289),(216,51290),(217,51291),(218,51292),(219,51293),(220,51181),(221,51181),(223,51181),(224,51181)],[(212,51286),(213,51287),(214,51288),(215,51289),(216,51290),(217,51291),(218,51292),(219,51293),(220,51294),(221,51182),(222,51182),(223,51182)],[(213,51287),(214,51288),(215,51289),(216,51290),(217,51291),(218,51292),(219,51293),(220,51294),(221,51295),(222,51183)],[(214,51288),(215,51289),(216,51290),(217,51291),(218,51292),(219,51293),(220,51294),(221,51295)],[(215,51289),(216,51290),(217,51291),(218,51292),(219,51293),(220,51294)],[(216,51290),(217,51291),(218,51292),(219,51293)],[(217,51291),(218,51292)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 225 data special 104 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<225,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 104≤a) (B : a≤104) (ab : a<b) (bc : b<c) (cn : c<225)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 225 a b) :
    special a b c=true∨CutOrSingle 225 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 225 data P (tree_support P M) data_size data_wf special rows 104 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof225_104
