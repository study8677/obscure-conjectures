import AWGNFourRayAmplitudeLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem normal_line_tends_zero_of_cross_bound {d : Nat}
    (A F P : Nat→Fin d→R) (β : Nat→R) (f : Fin d→R) (M : R)
    (line : ∀ t,∃ c:R,A t=(fun j=>c*F t j))
    (hf : ∀ j,RealConverges (fun t=>F t j) (f j))
    (divg : DivergesPositively (fun t=>β t*dot (F t) (P t)))
    (cap : ∃ N,∀ t,N≤t→realAbs (β t*dot (A t) (P t))≤M) :
    ∀ j,RealConverges (fun t=>A t j) 0 := by
  classical
  let c := fun t=>Classical.choose (line t)
  have hC t : A t=(fun j=>c t*F t j) := Classical.choose_spec (line t)
  have hu : RealConverges c 0 := by
    apply bounded_abs_product_diverging_factor c (fun t=>β t*dot (F t) (P t)) M divg
    obtain ⟨N,H⟩ := cap
    refine ⟨N,fun t ht=>?_⟩
    have A := H t ht
    rw [hC t,dot_scale_left_real] at A
    have E : β t*(c t*dot (F t) (P t))=c t*(β t*dot (F t) (P t)) := by grind
    rwa [E] at A
  intro j
  have L := limit_mul _ _ _ _ hu (hf j)
  have eq : (fun t=>c t*F t j)=(fun t=>A t j) := by
    funext t
    exact (congrFun (hC t) j).symm
  rwa [eq,AwgnFieldToolkit.zero_mul] at L

theorem opposite_normalized_weighted_amplitude
    (α w h : Nat→Fin 2→R) (a b : R) (ha : 0<a) (hb : b<0)
    (hm : ∀ t,AwgnFieldProjection.finSum (α t)=1)
    (hz : ∀ t,AwgnFieldProjection.finSum (fun i=>α t i*h t i)=0)
    (hw : ∀ i,RealConverges (fun t=>w t i) 0) (hw0 : ∀ t i,0<w t i)
    (hl : RealConverges (fun t=>w t 0*h t 0) a)
    (hr : RealConverges (fun t=>w t 1*h t 1) b) :
    DivergesPositively (fun t=>α t 0*h t 0) := by
  have E := limit_neg _ _ hr
  have K : (fun t=> -(w t 1*h t 1))=(fun t=>w t 1*(-h t 1)) := by
    funext t
    grind
  rw [K] at E
  exact opposite_weighted_amplitude_diverges α h hm hz
    (unscaled_divergence_of_weighted_positive_limit _ _ a ha (fun t=>hw0 t 0) (hw 0) hl)
    (unscaled_divergence_of_weighted_positive_limit _ _ (-b) (by grind) (fun t=>hw0 t 1) (hw 1) E)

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
