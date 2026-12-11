import AWGNCrossReceiverLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

/-- One oriented half of the cross argument. A single weighted heavy
receiver bounds the entire cancelling aggregate; a finite receiver then
transfers from the projected score back to the physical centroid. -/
theorem four_ray_oriented_side_limit {d : Nat}
    (A F P Z : Nat→Fin d→R) (β : Nat→R) (f z : Fin d→R)
    (K jl : R) (U Uf a B E J : Nat→R)
    (line : ∀ t,∃ c:R,A t=(fun j=>c*F t j))
    (hF : ∀ j,RealConverges (fun t=>F t j) (f j))
    (hZ : ∀ j,RealConverges (fun t=>Z t j) (z j))
    (divg : DivergesPositively (fun t=>β t*dot (F t) (P t)))
    (ha : RealConverges a 0) (hB : RealConverges B 0) (hE : RealConverges E K)
    (hJ : RealConverges J jl) (ha0 : ∀ t,0≤a t) (hB0 : ∀ t,0≤B t) (hJ0 : ∀ t,0≤J t)
    (hβ : ∀ t,0≤β t ∧ β t≤1)
    (hU : ∀ t,U t≤K) (hUf : ∀ t,Uf t≤K)
    (hD : ∀ t,β t*(K-U t)≤E t)
    (heavy : ∀ t,realAbs (β t*(U t-dot (A t) (P t)))≤a t*E t+B t)
    (receiver : ∀ t,realAbs (Uf t-dot (A t) (Z t))≤a t*(K-Uf t)+J t*B t) :
    (∀ j,RealConverges (fun t=>A t j) 0) ∧ RealConverges Uf 0 := by
  obtain ⟨M,N,Pc⟩ := weighted_cross_projection_uniform_abs U (fun t=>dot (A t) (P t))
    a B E β K hβ hU hD ha hB hE heavy
  have hAl := normal_line_tends_zero_of_cross_bound A F P β f M line hF divg ⟨N,Pc⟩
  refine ⟨hAl,?_⟩
  have Zl : RealConverges (fun t=>dot (A t) (Z t)) 0 := by
    have G := limit_dot _ _ _ _ hAl hZ
    have Q : dot (fun _=>0) z=0 := by
      unfold dot
      simp [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
    rwa [Q] at G
  exact finite_receiver_actual_vanishes Uf _ a B J K jl ha hB hJ ha0 hB0 hJ0 hUf Zl receiver

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
