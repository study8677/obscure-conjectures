import FastTree151
import FastReducedFactored

namespace A359009.FastProof151_67
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices151 FastTree151
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(136,286),(137,287),(138,288),(139,289),(140,290),(141,291),(142,292),(143,293),(144,294),(145,219),(146,219),(147,219),(148,219),(149,219),(150,219),(151,219)],[(137,287),(138,288),(139,289),(140,290),(141,291),(142,292),(143,293),(144,294),(145,295),(146,220),(147,220),(148,220),(149,220),(150,220)],[(138,288),(139,289),(140,290),(141,291),(142,292),(143,293),(144,294),(145,295),(146,296),(147,221),(148,221),(149,221)],[(139,289),(140,290),(141,291),(142,292),(143,293),(144,294),(145,295),(146,296),(147,297),(148,222)],[(140,290),(141,291),(142,292),(143,293),(144,294),(145,295),(146,296),(147,297)],[(141,291),(142,292),(143,293),(144,294),(145,295),(146,296)],[(142,292),(143,293),(144,294),(145,295)],[(143,293),(144,294)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedFactored.checkBlocks s 151 data special 67 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<151,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 67≤a) (B : a≤67) (ab : a<b) (bc : b<c) (cn : c<151)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 151 a b) :
    special a b c=true∨CutOrSingle 151 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 151 data P (tree_support P M) data_size data_wf special rows 67 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof151_67
