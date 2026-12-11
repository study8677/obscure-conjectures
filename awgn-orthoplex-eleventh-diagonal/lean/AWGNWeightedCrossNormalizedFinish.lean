import AWGNWeightedTwoGroupsSubreceiverBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

/-- One side of the four-ray cancellation after an owner-aware bound for
the whole target group and a dominated subreceiver. -/
theorem weighted_cross_normalized_side_limit {d f : Nat}
    (A F P : Nat→Fin d→R) (Z : Nat→Fin f→Fin d→R)
    (β : Nat→R) (fv : Fin d→R) (zv : Fin f→Fin d→R)
    (K : R) (U U₁ a b c d0 : Nat→R) (Uf : Nat→Fin f→R)
    (line : ∀ t,∃ c:R,A t=(fun j=>c*F t j))
    (limF : ∀ j,RealConverges (fun t=>F t j) (fv j))
    (limZ : ∀ i j,RealConverges (fun t=>Z t i j) (zv i j))
    (divg : DivergesPositively (fun t=>β t*dot (F t) (P t)))
    (aL : RealConverges a 0) (bL : RealConverges b 0)
    (cL : RealConverges c 0) (dL : RealConverges d0 0)
    (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t) (c0 : ∀ t,0≤c t) (d₀ : ∀ t,0≤d0 t)
    (hβ : ∀ t,0≤β t ∧ β t≤1)
    (hu : ∀ t,U t≤K) (hu1 : ∀ t,U₁ t≤K) (hf : ∀ t i,Uf t i≤K)
    (gap : ∀ t,β t*(K-U₁ t)≤K-U t)
    (cross : ∀ t,realAbs (U t-0)≤a t*(K-U t)+b t)
    (sub : ∀ t,realAbs (β t*(U₁ t-dot (A t) (P t)))≤a t*(K-U t)+b t)
    (receiver : ∀ t i,realAbs (Uf t i-dot (A t) (Z t i))≤c t*(K-Uf t i)+d0 t) :
    RealConverges U 0 ∧ (∀ j,RealConverges (fun t=>A t j) 0) ∧
      ∀ i,RealConverges (fun t=>Uf t i) 0 := by
  have Udiff := vanishing_projection_error_from_bounded_projected K 0 aL bL a0 b0 hu
    ⟨0,fun _ _=>AwgnFieldToolkit.le_refl⟩ cross
  have ZU : (fun t=>U t-0)=U := by funext t;grind only
  rw [ZU] at Udiff
  have EL := limit_sub _ _ _ _ (limit_const K) Udiff
  rw [show K-0=K by grind only] at EL
  obtain ⟨M,N,Pc⟩ := weighted_cross_projection_uniform_abs U₁ (fun t=>dot (A t) (P t))
    a b (fun t=>K-U t) β K hβ hu1 gap aL bL EL sub
  have Al := normal_line_tends_zero_of_cross_bound A F P β fv M line limF divg ⟨N,Pc⟩
  refine ⟨Udiff,Al,fun i=>?_⟩
  have Dl := limit_dot _ _ _ _ Al (limZ i)
  rw [AwgnFieldProjection.dot_comm,AwgnFieldProjection.dot_zero_right] at Dl
  have low : ∃ N,∀ t,N≤t→-(1:R)≤dot (A t) (Z t i) := by
    obtain ⟨N,H⟩ := Dl 1 (by grind)
    exact ⟨N,fun t nt=>by have J:=(H t nt).2;grind only⟩
  have L := vanishing_projection_error_from_bounded_projected K (-1) cL dL c0 d₀
    (fun t=>hf t i) low (fun t=>receiver t i)
  have G := limit_add _ _ _ _ L Dl
  have E : (fun t=>(Uf t i-dot (A t) (Z t i))+dot (A t) (Z t i))=(fun t=>Uf t i) := by
    funext t;grind only
  rwa [E,AwgnFieldToolkit.zero_add] at G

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
