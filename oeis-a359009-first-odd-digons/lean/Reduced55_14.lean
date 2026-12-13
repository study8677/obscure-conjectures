import Vertices55
import CanonicalRunReplay

namespace A359009.Reduced55_14
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices55
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(30,84),(32,85),(35,87),(39,90),(41,94),(42,96),(43,97),(44,70),(45,70),(47,70),(48,70),(49,70),(50,70),(51,70),(52,70),(53,70),(54,70),(55,70)],[(31,85),(33,86),(36,88),(40,91),(42,95),(43,97),(44,98),(45,71),(46,71),(47,71),(48,71),(49,71),(50,71),(51,71),(52,71),(53,71),(54,71)],[(32,86),(34,87),(38,89),(41,93),(43,96),(44,98),(45,99),(46,72),(47,72),(48,72),(49,72),(50,72),(51,72),(52,72),(53,72)],[(33,87),(35,88),(39,90),(42,94),(44,97),(45,99),(46,100),(47,73),(48,73),(49,73),(50,73),(51,73),(52,73)],[(34,88),(36,89),(40,91),(43,95),(44,98),(45,99),(46,100),(47,101),(48,74),(49,74),(50,74),(51,74)],[(35,89),(37,90),(41,92),(44,96),(45,99),(46,100),(47,101),(48,102),(49,75),(50,75)],[(36,90),(38,91),(41,93),(44,96),(45,99),(46,100),(47,101),(48,102),(49,103)],[(37,91),(39,92),(42,94),(44,97),(46,99),(47,101),(48,102)],[(38,92),(40,93),(43,95),(45,98),(46,100),(47,101)],[(39,93),(42,94),(44,97),(46,99)],[(40,94),(42,95),(44,97),(45,99)],[(41,95),(43,96),(44,98)],[(42,96),(43,97)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 55 14 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<55,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 14≤a) (U : a≤14) (ab : a<b) (bc : b<c) (cn : c<55)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 55 a b) :
    CutOrSingle 55 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 55 14 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced55_14
