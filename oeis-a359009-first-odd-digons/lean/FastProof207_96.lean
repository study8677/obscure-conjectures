import FastTree207
import FastReducedQuadratic

namespace A359009.FastProof207_96
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices207 FastTree207
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(194,43456),(195,43457),(196,43458),(197,43459),(198,43460),(199,43461),(200,43462),(201,43463),(202,43360),(203,43360),(205,43360),(206,43360),(207,43360)],[(195,43457),(196,43458),(197,43459),(198,43460),(199,43461),(200,43462),(201,43463),(202,43464),(203,43361),(204,43361),(205,43361),(206,43361)],[(196,43458),(197,43459),(198,43460),(199,43461),(200,43462),(201,43463),(202,43464),(203,43465),(204,43362),(205,43362)],[(197,43459),(198,43460),(199,43461),(200,43462),(201,43463),(202,43464),(203,43465),(204,43466)],[(198,43460),(199,43461),(200,43462),(201,43463),(202,43464),(203,43465)],[(199,43461),(200,43462),(201,43463),(202,43464)],[(200,43462),(201,43463)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 207 data special 96 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<207,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 96≤a) (B : a≤96) (ab : a<b) (bc : b<c) (cn : c<207)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 207 a b) :
    special a b c=true∨CutOrSingle 207 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 207 data P (tree_support P M) data_size data_wf special rows 96 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof207_96
