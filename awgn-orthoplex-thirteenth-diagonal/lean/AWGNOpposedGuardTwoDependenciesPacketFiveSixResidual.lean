import AWGNOpposedGuardTwoDependenciesBudgetFiveSixResidual
import AWGNZeroMergedBlocksTargetEdges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 5000000 in
theorem opposed_guard_zero_merged_packet_two_dependencies_fiveSixResidual {m n a e b k : Nat}
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (γ : Nat→Fin a→R) (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin e→Fin (n+6)→R) (B : Fin (b+1)→CentroidBlock m)
    (bg : ∀ i,good (B i)) (bd : ∀ i a,B i≠A a)
    (v : CentroidBlock m→Fin (n+6)→R) (ω : CentroidBlock m→R) (bz : ∀ i,ω (B i)=0)
    (l : Fin (b+1)→R) (lp : ∀ j,0<l j) (lz : coordinates (fun j=>v (B j)) l=(fun _=>0))
    (pc : SimplexCompactCovering W W0 Z o good B s K S v id)
    (D : CentroidBlock m) (dg : good D) (dd : ∀ i,D≠A i) (dz : ω D=0)
    (gw : pc.weight=0) (c : R) (cp : 0<c) (dv : ∀ j,pc.val j= -(c*v D j))
    (C : Fin k→Fin 2→CentroidBlock m) (cg : ∀ i j,good (C i j)) (cd : ∀ i j q,C i j≠A q)
    (cz : ∀ i j,ω (C i j)=0) (lC : Fin k→Fin 2→R) (lpC : ∀ i j,0<lC i j)
    (lzC : ∀ i,coordinates (fun j=>v (C i j)) (lC i)=(fun _=>0))
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
       (∀ j,dot (v (B j)) x=0)→(∀ i j,dot (v (C i j)) x=0)→dot (v D) x=0→x=(fun _=>0)) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let hw := frame.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ Nonempty
      (ZeroMergedBlockCrossPacket (fun t=>W (σ t)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K S A (fun t=>γ (σ t))) := by
  intro U hw inv probe invL vL
  obtain ⟨r,p,loc,po,pi,co,_,hp⟩ :=
    selected_union_owner_frame W hw o A (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,P0,a,b,M,M0,ML,a0,b0,aL,bL,err,axis,coef⟩ :=
    two_dependencies_and_divergent_guard_closes_merge_with_budget_fiveSixResidual W W0 WL Z o good s K H Q S G sp frame
      A ag (fun i j h=>ai h) p loc pi po co hp γ γp γm rate E B bg bd v ω bz l lp lz
      pc D dg dd dz gw c cp dv C cg cd cz lC lpC lzC span probe invL vL
  exact ⟨σ,ss,⟨⟨r,p,loc,po,(fun t=>hp (σ t)),P0,a,b,M,a0,b0,M0,aL,bL,ML,err,axis,coef⟩⟩⟩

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
