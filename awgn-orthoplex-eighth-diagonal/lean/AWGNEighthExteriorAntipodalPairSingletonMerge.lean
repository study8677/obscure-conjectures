import AWGNPairSingletonFixedTwoProbes
import AWGNEighthPhysicalTwoPairsExteriorDispatch
import AWGNDualOwnRowsAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

theorem antipodal_positive_pair_ratio {d : Nat} (p q : Fin d→R)
    (H : ∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) :
    ∃ c:R,0<c ∧ ∀ j,p j= -(c*q j) := by
  obtain ⟨a,b,ap,bp,H⟩ := H
  have pos := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
  refine ⟨b/a,pos,fun j=>?_⟩
  have aN : a≠0 := by grind only
  have E := div_mul_cancel (a:=b) aN
  have I := div_mul_cancel (a:=1) aN
  have P := congrArg (fun r:R=>r*(1/a)) (H j)
  grind only

set_option maxHeartbeats 1750000 in
theorem eighth_exterior_antipodal_pair_singleton_two_probe_merge {m n : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (A : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (α : Nat→Fin 2→R) (w : Nat→R) (p e q : Fin (n+4)→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1) (wp : ∀ t,0<w t)
    (ep : 0<dot e e) (qp : 0<dot q q) (eq : dot e q=0)
    (ant : ∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) :
    let F := fun t E=>orthogonalResidual (W t) (hw t) (Z t E)
    let inv := fun t E=>compactSiteWeight (fun _ : Fin 1=>Z t E) 0
    (∀ j,RealConverges (fun t=>inv t (A 1)*F t (A 1) j) (e j)) →
    (∀ j,RealConverges (fun t=>inv t D*F t D j) (q j)) →
    (∀ j,RealConverges (fun t=>w t*coordinates (fun i=>F t (A i)) (α t) j) (p j)) →
    (∀ i,RealConverges (fun t=>inv t (A i)/(w t*α t i)) 0) →
    ∃ c:R,0<c ∧ ∃ J : Nat,∃ Θ : Nat→Fin 2→R,∃ lam mu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/inv (t+J) D) c ∧
      (∀ t,finSum (Θ t)=lam t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
      let M := fun t j=>coordinates (fun i=>Z (t+J) (A i)) (Θ t) j+mu t*Z (t+J) D j
      let Res := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (M t)
      (∀ t,dot e (Res t)=0 ∧ dot q (Res t)=0) := by
  intro F inv aL qL pL rate
  obtain ⟨c,cp,op⟩ := antipodal_positive_pair_ratio p q ant
  obtain ⟨J,Θ,lam,mu,ms,rl,tm,cmp,zero⟩ := antipodal_pair_singleton_fixed_two_probe_balance
    (fun t i=>F t (A i)) (fun t=>F t D) α (fun t i=>inv t (A i)) w (fun t=>inv t D)
    ap am wp (fun _=>compact_weight_positive _ _) e q p c ep qp eq cp op aL qL pL rate
  refine ⟨c,cp,J,Θ,lam,mu,ms,rl,tm,cmp,fun t=>?_⟩
  have E : orthogonalResidual (W (t+J)) (hw (t+J))
      (fun j=>coordinates (fun i=>Z (t+J) (A i)) (Θ t) j+mu t*Z (t+J) D j)=
      (fun j=>coordinates (fun i=>F (t+J) (A i)) (Θ t) j+mu t*F (t+J) D j) := by
    rw [orthogonal_residual_add_vectors,weighted_projection_residual_commute,fixed_frame_residual_scale]
  dsimp only
  rw [E]
  exact zero t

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
