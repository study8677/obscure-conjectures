import CirclePolynomials
import ComplexPair
import PrimitivePolynomial

namespace A401089.PhasePolynomial

open Lean.Grind
open RationalCauchy ComplexPair
attribute [local instance] Ring.intCast

theorem completion_int_nonzero (i : Int) (hi : i≠0) : (i : Completion)≠0 := by
  intro he
  change const (i:Rat) = const (0:Rat) at he
  exact hi (Rat.intCast_eq_zero_iff.mp (const_injective he))

theorem cauchy_complex_int_nonzero (i : Int) (hi : i≠0) :
    (i : ComplexPair Completion)≠0 := intCast_nonzero completion_int_nonzero i hi

theorem phase_power (P : Int → Completion × Completion) (a : Int)
    (h0 : P 0=(1,0))
    (ha : ∀ i j, P (i+j)=OrderedCircle.cmul (P i) (P j)) (j : Nat) :
    (ofPair (P a))^j = ofPair (P (a*(j:Int))) := by
  induction j with
  | zero =>
    rw [Semiring.pow_zero]
    have e : a*(0:Nat)=0 := by omega
    rw [e,h0]
    rfl
  | succ j ih =>
    rw [Semiring.pow_succ,ih]
    have e : a*((j+1:Nat):Int)=a*(j:Int)+a := by
      have hcast : ((j+1:Nat):Int)=(j:Int)+1 := Int.natCast_add_one j
      rw [hcast]
      grind
    rw [e,ha,ofPair_mul]

theorem primitive_root_exists (n : Nat) (hn : 2≤n) :
    ∃ x : ComplexPair Completion, x^n=1 ∧
      ∀ j : Nat, 0<j → j<n → x^j≠1 := by
  obtain ⟨P,h0,_,ha,_,_,hN,hnon⟩ :=
    CirclePolynomials.exists_primitive_ordered_phase n hn
  refine ⟨ofPair (P 2),?_,?_⟩
  · rw [phase_power P 2 h0 ha,hN]
    rfl
  · intro j hj0 hjn
    rw [phase_power P 2 h0 ha]
    intro h
    have hr := congrArg ComplexPair.re h
    have hi := congrArg ComplexPair.im h
    change (P (2*(j:Int))).1=1 at hr
    change (P (2*(j:Int))).2=0 at hi
    exact hnon (2*(j:Int)) (by omega) (by omega) (Prod.ext hr hi)

/-- Instantiate integer polynomial annihilation in the actual constructed
complex-pair domain, for a root of each exact order n≥2. -/
theorem primitive_root_monic (n : Nat) (hn : 2≤n) :
    ∃ x : ComplexPair Completion, x^n=1 ∧
      (∀ j : Nat, 0<j → j<n → x^j≠1) ∧ ∃ d f g,
        0<d ∧ f d=1 ∧ PrimitivePolynomial.Upper f (d+1) ∧
        PrimitivePolynomial.ZeroAt x f ∧ d≤n ∧
        g (n-d)=1 ∧ PrimitivePolynomial.Upper g (n-d+1) ∧
        (∀ i, PrimitivePolynomial.mul f g i =
          PrimitivePolynomial.sub (PrimitivePolynomial.monomial n)
            (PrimitivePolynomial.monomial 0) i) ∧
        ∀ M H, PrimitivePolynomial.Upper H M → PrimitivePolynomial.ZeroAt x H →
          ∃ q, PrimitivePolynomial.Upper q M ∧ ∀ i, H i=PrimitivePolynomial.mul f q i := by
  obtain ⟨x,hx,hpr⟩ := primitive_root_exists n hn
  exact ⟨x,hx,hpr,PrimitivePolynomial.root_monic_annihilator x n (by omega) hx
    cauchy_complex_int_nonzero no_zero_divisors⟩

end A401089.PhasePolynomial
