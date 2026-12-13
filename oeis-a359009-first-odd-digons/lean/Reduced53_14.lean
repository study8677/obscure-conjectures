import Vertices53
import CanonicalRunReplay

namespace A359009.Reduced53_14
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices53
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def data : Array (Array (List (Nat×Nat))) := #[
  #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(31,82),(34,84),(38,87),(40,91),(41,93),(42,94),(43,68),(44,68),(45,68),(46,68),(47,68),(48,68),(49,68),(50,68),(51,68),(52,68),(53,68)],[(32,83),(35,85),(39,88),(41,92),(42,94),(43,95),(44,69),(45,69),(46,69),(47,69),(48,69),(49,69),(50,69),(51,69),(52,69)],[(33,84),(37,86),(40,90),(42,93),(43,95),(44,96),(45,70),(46,70),(47,70),(48,70),(49,70),(50,70),(51,70)],[(34,85),(38,87),(41,91),(43,94),(44,96),(45,97),(46,71),(47,71),(48,71),(49,71),(50,71)],[(35,86),(39,88),(42,92),(43,95),(44,96),(45,97),(46,98),(47,72),(48,72),(49,72)],[(36,87),(40,89),(42,93),(44,95),(45,97),(46,98),(47,99),(48,73)],[(37,88),(40,90),(42,93),(44,95),(45,97),(46,98),(47,99)],[(38,89),(41,91),(43,94),(44,96),(45,97),(46,98)],[(40,90),(42,93),(44,95),(45,97)],[(40,91),(42,93),(44,95)],[(41,92),(43,94)],[(42,93)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

theorem verified : verifyReduced s 53 14 boxes data=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem safe (P : Nat→ComplexPair R) (H : ∀ i<53,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 14≤a) (U : a≤14) (ab : a<b) (bc : b<c) (cn : c<53)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 53 a b) :
    CutOrSingle 53 P a b c := by
  have T : data.size=1 := rfl
  exact reduced_sound (by decide) 53 14 boxes P H data verified a b c L
    (Nat.lt_of_le_of_lt U (by rw [T]; decide)) ab bc cn lc uc

end A359009.Reduced53_14
