import ThirdRadiusShape

namespace A238822Even.ResidueLift

open Lean.Grind A401089 RootCharacterSum PolynomialFrobenius
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

/-- Explicit radius families, rather than exponent-multiset invariance. -/
theorem even_radius_zero_shape (k a b c : Nat) (hk : 0<k)
    (a0 : 0<a) (aB : a<6*k) (b0 : 0<b) (bB : b<6*k) (c0 : 0<c) (cB : c<6*k)
    (x : A) (hx : IsExactRoot x (6*(2*k)))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    sumR (signed (6*(2*k)) a b c) (fun j => x^j)=0 ↔
      Opposite k (a,b,c) ∨ TriFold (2*k) (a,b,c) ∨
        (∃ m, 2*k=10*m ∧ (a,b,c)∈exceptionalRadii m) := by
  have main := even_root_classification (2*k) a b c (by omega) (by omega)
    a0 (by omega) b0 (by omega) c0 (by omega) x hx hInt dom
  rw [main]
  have half := half_turn_shape_iff aB bB cB
  have third := third_turn_shape_iff (n:=2*k) a0 (by omega : a<3*(2*k)) b0 (by omega : b<3*(2*k)) c0 (by omega : c<3*(2*k))
  rw [show 2*(6*k)=6*(2*k) by omega,show 6*k=3*(2*k) by omega] at half
  exact or_congr half (or_congr third Iff.rfl)

end A238822Even.ResidueLift


open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
