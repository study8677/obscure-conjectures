import FastTree151
import FastReducedFactored

namespace A359009.FastProof151_66
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices151 FastTree151
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(134,284),(135,285),(136,286),(137,287),(138,288),(139,289),(140,290),(141,291),(142,292),(143,293),(144,218),(145,218),(146,218),(147,218),(148,218),(149,218),(150,218),(151,218)],[(135,285),(136,286),(137,287),(138,288),(139,289),(140,290),(141,291),(142,292),(143,293),(144,294),(145,219),(146,219),(147,219),(148,219),(149,219),(150,219)],[(136,286),(137,287),(138,288),(139,289),(140,290),(141,291),(142,292),(143,293),(144,294),(145,295),(146,220),(147,220),(148,220),(149,220)],[(137,287),(138,288),(139,289),(140,290),(141,291),(142,292),(143,293),(144,294),(145,295),(146,296),(147,221),(148,221)],[(138,288),(139,289),(140,290),(141,291),(142,292),(143,293),(144,294),(145,295),(146,296),(147,297)],[(139,289),(140,290),(141,291),(142,292),(143,293),(144,294),(145,295),(146,296)],[(140,290),(141,291),(142,292),(143,293),(144,294),(145,295)],[(141,291),(142,292),(143,293),(144,294)],[(142,292),(143,293)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 151 data special 66 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<151,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 66≤a) (B : a≤66) (ab : a<b) (bc : b<c) (cn : c<151)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 151 a b) :
    special a b c=true∨CutOrSingle 151 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 151 data P (tree_support P M) data_size data_wf special rows 66 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof151_66
