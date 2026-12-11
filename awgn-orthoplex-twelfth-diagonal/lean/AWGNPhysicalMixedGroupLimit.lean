import AWGNPhysicalMixedGroupBudget
import AWGNMultiscaleDeficitLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_nonneg CoordinateIndependent)

noncomputable def groupedA {a b f d : Nat} (X : Fin ((a+b)+f)→Fin d→R) (w : Fin a→R) :=
  coordinates (fun i=>X (triA i)) w
noncomputable def groupedB {a b f d : Nat} (X : Fin ((a+b)+f)→Fin d→R) (w : Fin b→R) :=
  coordinates (fun j=>X (triB j)) w

/-- A sequence of real physical site pairs: the two-group error vanishes
under the four dimensionless balance limits, with no cross-group scale ratio. -/
theorem physical_mixed_group_projection_limit {a b f d : Nat}
    (x y : Nat→Fin ((a+b)+f)→Fin d→R) (T LA LB : Nat→R) (K : R)
    (ht : ∀ t,0<T t) (hk : 0≤K) (hLA : ∀ t,0≤LA t) (hLB : ∀ t,0≤LB t)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R)
    (hα0 : ∀ t i,0≤α t i) (hβ0 : ∀ t j,0≤β t j)
    (hα : ∀ t,finSum (α t)=1) (hβ : ∀ t,finSum (β t)=1)
    (hV : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t))) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let V := fun t=>physicalAxis (x t) (y t)
    let N := fun t=>siteProfile (X t)
    let C : R := K+1
    let s := fun t=>(1:R)/T t
    let P := fun t=>2*C*finSum (fun i=>α t i*N t (triA i))
    let Q := fun t=>C*finSum (fun j=>β t j*N t (triB j))
    let SB := fun t=>finSum (fun j : Fin b=>N t (triB j)*N t (triB j))
    let SF := fun t=>finSum (fun l : Fin f=>N t (triF l)*N t (triF l))
    let U := fun t=>dot (groupedA (X t) (α t)) (groupedB (X t) (β t))
    let W := fun t=>dot
      (orthogonalResidual (V t) (hV t) (groupedA (X t) (α t)))
      (orthogonalResidual (V t) (hV t) (groupedB (X t) (β t)))
    (∀ t i,N t (triA i)≤LA t*α t i)→(∀ t j,N t (triB j)≤LB t*β t j)→
    (∀ t,(C*s t*s t)*finSum (fun i=>N t i*N t i)≤1/2)→
    RealConverges (fun t=>P t*s t*s t*LA t) 0→
    RealConverges (fun t=>Q t*s t*s t*LB t) 0→
    RealConverges (fun t=>C*s t*s t*SB t) 0→
    RealConverges (fun t=>P t*Q t*s t*s t*SF t) 0→
    (∃ L : R,∃ N : Nat,∀ t,N≤t→L≤W t)→
    RealConverges (fun t=>U t-W t) 0 := by
  intro X V N C s P Q SB SF U W balA balB small ha hb hr hf hL
  let av := fun t=>P t*s t*s t*LA t
  let bv := fun t=>Q t*s t*s t*LB t
  let rv := fun t=>C*s t*s t*SB t
  let fv := fun t=>P t*Q t*s t*s t*SF t
  let E := fun t=>finSum (fun j=>β t j*finSum (fun i=>α t i*(K-dot (X t (triA i)) (X t (triB j)))))
  have c0 : 0≤C := by dsimp [C]; grind
  have sp t : 0≤s t := AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht t))
  have n0 t i : 0≤N t i := by have J:=site_profile_ge_one (X t) i;grind
  have p0 t : 0≤P t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (by grind) c0)
    (finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα0 t i) (n0 t _)))
  have q0 t : 0≤Q t := AwgnFieldToolkit.mul_nonneg c0
    (finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hβ0 t i) (n0 t _)))
  have sf0 t : 0≤SF t := finSum_nonneg _ (fun _=>AwgnFieldToolkit.mul_nonneg (n0 t _) (n0 t _))
  have sb0 t : 0≤SB t := finSum_nonneg _ (fun _=>AwgnFieldToolkit.mul_nonneg (n0 t _) (n0 t _))
  have av0 t : 0≤av t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (p0 t) (sp t)) (sp t)) (hLA t)
  have bv0 t : 0≤bv t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (q0 t) (sp t)) (sp t)) (hLB t)
  have rv0 t : 0≤rv t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg c0 (sp t)) (sp t)) (sb0 t)
  have fv0 t : 0≤fv t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (p0 t) (q0 t)) (sp t)) (sp t)) (sf0 t)
  have eq t : E t=K-U t :=
    weighted_centroid_deficit_identity (fun i=>X t (triA i)) (fun j=>X t (triB j))
      (α t) (β t) K (hα t) (hβ t)
  have hU t : U t≤K := by
    have J i j : 0≤K-dot (X t (triA i)) (X t (triB j)) := by
      obtain ⟨A,B,C,D⟩ := cap t _ _ (triA_ne_triB i j)
      exact (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
    have E0 : 0≤E t := finSum_nonneg _ (fun j=>AwgnFieldToolkit.mul_nonneg (hβ0 t j)
      (finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα0 t i) (J i j))))
    rw [eq t] at E0
    grind
  obtain ⟨L,hl⟩ := hL
  apply mixed_profile_budget_limit U W av bv rv fv K L ha hb hr hf av0 bv0 rv0 fv0 hU hl
  intro t
  obtain ⟨h,H⟩ := physical_mixed_group_projection_budget (x t) (y t) (T t) K (s t) (LA t) (LB t)
    (ht t) hk rfl (hLA t) (hu t) (cap t) (α t) (β t) (hα0 t) (hβ0 t)
    (balA t) (balB t) (small t)
  change realAbs (U t-W t)≤P t*s t*s t*LA t*E t+
      2*(Q t*s t)*((s t+P t*s t*s t*s t*LA t)*LB t*E t+
      (C*P t*s t*s t*s t*SF t)*SB t)+P t*Q t*s t*s t*SF t at H
  rw [←eq t]
  dsimp only [av,bv,rv,fv]
  grind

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
