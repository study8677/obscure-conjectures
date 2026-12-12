import FixedRootTables
import OddCertificate

namespace A401089.OddSemanticLink
open Lean.Grind PolynomialFrobenius RootCharacterSum FixedRootTables
attribute [local instance] Ring.intCast Semiring.natCast

variable {A : Type} [CommRing A]

theorem oddPacked_eq (D k e : Nat) (hD : D=1 ∨ D=3) :
    PentagonOdd.packed D k e=packedPair false D (k,e) := by
  have hE (l : List Int) : PentagonOdd.encode l=PentagonRadix.encode 128 l := by
    induction l with
    | nil => rfl
    | cons a as ih =>
      change a+128*PentagonOdd.encode as=a+128*PentagonRadix.encode 128 as
      rw [ih]
  unfold PentagonOdd.packed packedPair pairedPowers packedPower
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,hE]
  rcases hD with rfl | rfl <;> rfl

def fiveTerms (p : Bool) (D a b c d e : Nat) : List Nat :=
  [(0,a),(1,b),(2,c),(3,d),(4,e)].flatMap (pairedPowers p D)

def meanTerms (p : Bool) (D a b c d e : Nat) : List Nat :=
  [(0,a),(0,b),(0,c),(0,d),(0,e)].flatMap (pairedPowers p D)

theorem odd_root_fourier (D parity a b c d e : Nat) (hD : D=1 ∨ D=3) (hp : parity<2)
    (x : A) (hx : IsExactRoot x (10*D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (ha : a∈PentagonOdd.domain D parity) (hb : b∈PentagonOdd.domain D parity)
    (hc : c∈PentagonOdd.domain D parity) (hd : d∈PentagonOdd.domain D parity)
    (he : e∈PentagonOdd.domain D parity)
    (hf : sumR (fiveTerms false D a b c d e) (fun j => x^j)=0) :
    (a=b ∧ a=c ∧ a=d ∧ a=e) ∨ sumR (meanTerms false D a b c d e) (fun j => x^j)=0 := by
  have hPack := (packedPairs_zero_iff false D hD x hx hInt dom
    [(0,a),(1,b),(2,c),(3,d),(4,e)] (by simp)).mpr hf
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,
    ← oddPacked_eq D _ _ hD,← Int.add_assoc] at hPack
  rcases PentagonOdd.odd_zero_fourier D parity a b c d e hD hp ha hb hc hd he hPack with h | h
  · exact Or.inl h
  · right
    apply (packedPairs_zero_iff false D hD x hx hInt dom
      [(0,a),(0,b),(0,c),(0,d),(0,e)] (by simp)).mp
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,
      ← oddPacked_eq D _ _ hD,← Int.add_assoc] using h

end A401089.OddSemanticLink
