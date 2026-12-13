import Vertices51
import CanonicalRunReplay

namespace A359009.Reduced51_21
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices51
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(44,94),(45,95),(46,96),(47,97),(48,98),(49,73),(50,73),(51,73)],[(45,95),(46,96),(47,97),(48,98),(49,99),(50,74)],[(46,96),(47,97),(48,98),(49,99)],[(47,97),(48,98)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(46,96),(47,97),(48,98),(49,99),(50,74),(51,74)],[(47,97),(48,98),(49,99),(50,100)],[(48,98),(49,99)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(48,98),(49,99),(50,100),(51,75)],[(49,99),(50,100)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(50,100),(51,101)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 51 21 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<51,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 21≤a) (U : a≤24) (ab : a<b) (bc : b<c) (cn : c<51)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 51 a b) :
    CutOrSingle 51 P a b c := by
  have T : data.size=4 := rfl
  exact reduced_sound (by decide) 51 21 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced51_21
