import FastTree139
import FastReducedQuadratic

namespace A359009.FastProof139_60
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices139 FastTree139
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(123,19719),(125,19719),(126,19724),(127,19725),(128,19726),(129,19727),(130,19728),(131,19729),(132,19660),(133,19660),(135,19660),(137,19660),(138,19660),(139,19660)],[(124,19720),(125,19723),(126,19724),(127,19725),(128,19726),(129,19727),(130,19728),(131,19729),(132,19730),(133,19661),(134,19661),(136,19660),(138,19660)],[(124,19722),(125,19723),(126,19724),(127,19725),(128,19726),(129,19727),(130,19728),(131,19729),(132,19730),(133,19731),(134,19662),(135,19662),(137,19662)],[(125,19723),(126,19724),(127,19725),(128,19726),(129,19727),(130,19728),(131,19729),(132,19730),(133,19731),(134,19732),(135,19663),(136,19663)],[(126,19724),(127,19725),(128,19726),(129,19727),(130,19728),(131,19729),(132,19730),(133,19731),(134,19732),(135,19733)],[(127,19725),(128,19726),(129,19727),(130,19728),(131,19729),(132,19730),(133,19731),(134,19732)],[(128,19726),(129,19727),(130,19728),(131,19729),(132,19730),(133,19731)],[(129,19727),(130,19728),(131,19729),(132,19730)],[(130,19728),(131,19729)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 139 data special 60 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<139,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 60≤a) (B : a≤60) (ab : a<b) (bc : b<c) (cn : c<139)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 139 a b) :
    special a b c=true∨CutOrSingle 139 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 139 data P (tree_support P M) data_size data_wf special rows 60 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof139_60
