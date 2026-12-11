import AWGNEighthExteriorAntipodalDualMerge
import AWGNDualPairConvexProbeFullRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 1600000 in
theorem eighth_exterior_antipodal_two_pair_three_probe_merge_with_full_rate {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (A B : Nat→Fin 2→Fin d→R) (s : Nat→R) (α β : Nat→Fin 2→R)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (e f p q : Fin d→R)
    (ep : 0<dot e e) (fp : 0<dot f f) (qp : 0<dot q q)
    (ef : dot e f=0) (eq : dot e q=0) (fq : dot f q=0)
    (ant : ∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0)
    (PA : normalizedPhysicalPairPacket W hw A s α w e p)
    (PB : normalizedPhysicalPairPacket W hw B s β u f q) :
    ∃ c:R,0<c ∧ dot p q= -(c*dot q q) ∧
    ∃ J : Nat, ∃ Θ Γ : Nat→Fin 2→R, ∃ lam mu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/u (t+J)) c ∧
      (∀ t,finSum (Θ t)=lam t ∧ finSum (Γ t)=mu t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
      (∀ t i,0<Γ t i ∧ mu t*β (t+J) i≤2*Γ t i ∧ Γ t i≤2*(mu t*β (t+J) i)) ∧
      let ref : Fin 3→Fin d→R := Fin.cases e (Fin.cases f (fun _ : Fin 1=>q))
      let Y := fun t=>orthogonalResidual (W (t+J)) (hw (t+J))
        (fun j=>coordinates (A (t+J)) (Θ t) j+coordinates (B (t+J)) (Γ t) j)
      (∀ t i,dot (ref i) (Y t)=0) ∧
      ∀ j,RealConverges (fun t=>(w (t+J)/lam t)*Y t j) 0 := by
  obtain ⟨c,cp,P⟩ := antipodal_positive_pair_ratio p q ant
  have pE : p = (fun j=> (-c)*q j) := by
    funext j
    rw [P j]
    grind only
  have qE : q = (fun j=> (1:R)*q j) := by funext j; grind only
  have PA' : normalizedPhysicalPairPacket W hw A s α w e (fun j=> (-c)*q j) := pE ▸ PA
  have PB' : normalizedPhysicalPairPacket W hw B s β u f (fun j=> (1:R)*q j) := qE ▸ PB
  have ab : (-c)*(1:R)<0 := by grind only
  have H := dual_pair_convex_fixed_probe_balance_with_full_rate W hw A B s α β am bm w u wp up
    e f q (-c) 1 ep fp qp ab ef eq fq PA' PB'
  have rat : -((-c)/(1:R))=c := by
    grind only
  rw [rat] at H
  refine ⟨c,cp,?_,H⟩
  calc
    dot p q = dot (fun j=> (-c)*q j) q := congrArg (fun r=>dot r q) pE
    _ = -(c*dot q q) := by rw [dot_scale_left_real];grind only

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
