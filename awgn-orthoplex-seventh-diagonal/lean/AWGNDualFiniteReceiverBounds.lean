import AWGNDualPhysicalBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum)
open AwgnFieldToolkit (le_of_lt)

theorem finite_convergent_family_has_uniform_absolute_bound {k : Nat}
    (X : Nat→Fin k→R) (v : Fin k→R) (h : ∀ i,RealConverges (fun t=>X t i) (v i)) :
    ∃ B:R,0<B∧∀ t i,realAbs (X t i)≤B := by
  induction k with
  | zero => exact ⟨1,by grind only,fun _ i=>Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨A,ap,ah⟩ := dual_global_positive_bound_of_convergence (fun t=>X t 0) (v 0) (h 0)
    obtain ⟨B,bp,bh⟩ := ih (fun t i=>X t i.succ) (fun i=>v i.succ) (fun i=>h i.succ)
    refine ⟨A+B,by grind only,fun t i=>?_⟩
    exact Fin.cases (by have J:=ah t;grind only) (fun i=>by have J:=bh t i;grind only) i

theorem finite_receiver_profiles_have_uniform_bound {m d k : Nat}
    (Z : Nat→CentroidBlock m→Fin d→R) (F : Fin k→CentroidBlock m)
    (v : Fin k→Fin d→R) (h : ∀ i j,RealConverges (fun t=>Z t (F i) j) (v i j)) :
    ∃ B:R,0<B∧∀ t i,centroidRawProfile (Z t (F i))≤B := by
  let P := fun t i=>centroidRawProfile (Z t (F i))
  have l i : RealConverges (fun t=>P t i) (1+coordSize (v i)) := by
    have H := weighted_site_profile_limit (fun t (_ : Fin 1)=>Z t (F i)) (fun _=>1) 1 (v i) 0
      (fun _=>by grind only) (limit_const 1) (fun j=>by
        simpa only [Lean.Grind.Semiring.one_mul] using h i j)
    simpa only [P,siteProfile,centroidRawProfile,Lean.Grind.Semiring.one_mul] using H
  obtain ⟨B,bp,bh⟩ := finite_convergent_family_has_uniform_absolute_bound P _ l
  exact ⟨B,bp,fun t i=>by have H:=bh t i;have G:=realAbs_bounds (P t i);change P t i≤_;grind only⟩

theorem moving_owner_finite_receiver_uniform_dot {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R) (X : Nat→Fin d→R) (v : Fin d→R)
    (wl : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (xl : ∀ j,RealConverges (fun t=>X t j) (v j)) :
    ∃ B:R,0<B∧∀ t i,realAbs (dot (X t) (W t i))≤B :=
  finite_convergent_family_has_uniform_absolute_bound (fun t i=>dot (X t) (W t i)) _
    (fun i=>limit_dot _ _ _ _ xl (wl i))

theorem source_profile_majorant_strict {m d a : Nat} (i : Fin a)
    (Z : Nat→CentroidBlock m→Fin d→R) (A : Fin a→CentroidBlock m)
    (α : Nat→Fin a→R) (L : Nat→R) (a0 : ∀ t,0≤α t i)
    (b : ∀ t,centroidRawProfile (Z t (A i))≤L t*α t i) :
    ∀ t,0<L t := by
  intro t
  have H := b t
  have N : 1≤centroidRawProfile (Z t (A i)) := site_profile_ge_one (fun _ : Fin 1=>Z t (A i)) 0
  by_cases E : 0<L t
  · exact E
  · have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show L t≤0 by grind only) (a0 t)
    grind only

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
