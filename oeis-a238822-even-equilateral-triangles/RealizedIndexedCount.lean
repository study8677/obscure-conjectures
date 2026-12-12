import EquilateralIntersections
import PhasePolynomial

namespace EquilateralChord.RealizedIndexedCount
open Lean.Grind Std A401089 RationalCauchy ComplexPair SupportGeometry
open EvenChordGeometry IndexedCount

/-- Realize the indexed finite chord configurations in the constructed
ordered Cauchy-completion phase. This is not yet a bijection to triangle vertex sets. -/
theorem realized_indexed_count (k : Nat) (hk : 0<k) :
    ∃ P : Int → Completion × Completion,
      P 0=(1,0) ∧ P (12*(k:Int))=(-1,0) ∧
      (∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b)) ∧
      (∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) ∧
      (∀ j, 0<j → j<12*(k:Int) → 0<(P j).2) ∧
      (indexedChords (circleZ P 1) k).Nodup ∧
      (indexedChords (circleZ P 1) k).length=
        k*((2*k+1)^3-(18*k-5+(if k%5=0 then 12 else 0))) := by
  obtain ⟨P,h0,hN,ha,hu,hs,_,_⟩ := CirclePolynomials.exists_primitive_ordered_phase (12*k) (by omega)
  push_cast at hN hs
  have root := circle_root P k hk h0 hN ha hs
  exact ⟨P,h0,hN,ha,hu,hs,indexedChords_nodup _ k,
    indexedChords_length (circleZ P 1) k hk root PhasePolynomial.cauchy_complex_int_nonzero⟩

end EquilateralChord.RealizedIndexedCount
