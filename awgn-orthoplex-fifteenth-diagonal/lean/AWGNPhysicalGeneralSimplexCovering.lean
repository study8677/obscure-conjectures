import AWGNSimplexCoveringCompact
import AWGNPhysicalSimplexOwnerCompactExactPacket
import AWGNPhysicalMixedFrameLimitGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8000000 in
theorem physical_general_simplex_covering_with_weights {m n d k : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (B : Fin (k+1)→CentroidBlock m) (bg : ∀ i,good (B i))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (l : Fin (k+1)→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (aff : ∀ c : Fin (k+1)→R,finSum c=0→coordinates (fun i=>v (B i)) c=(fun _=>0)→∀ i,c i=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧ ∃ p : SimplexCompactCovering W W0 Z o good B s K S v τ,
      ∃ lam : Nat→Fin (k+1)→R,∃ den : Nat→R,
      (∀ t i,0<lam t i) ∧ (∀ i,RealConverges (fun t=>lam t i) (l i)) ∧ (∀ t,0<den t) ∧
      ∀ t i,p.α t i=lam t i*inv (τ t) (B i)/den t := by
  intro inv wL vL
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,wh,_,_,_,gc,xc,sm,gs,xs,cap⟩ := fr
  obtain ⟨ζ,zs,r,p,loc,po,cov,_,h,α,lam,LA,ap,αm,la0,maj,laL,lamp,lamL,denP,dens,_,_,a,a0,aL,ext,
    b,c,b0,bL,c0,cL,axis,coeff,ωB,vB,ωB0,ωBL,vBL,vBmass,vBW,vBE⟩ :=
    physical_simplex_owner_compact_exact_packet W W0 wh WL o B Z good og bg s K H Q S G s0 H0 Q0 S0 G0
      ω v (fun i=>v (B i)) l lp lm lz aff (fun i j=>vL _ (bg i) j)
      wL vL shr gc xc sm gs xs cap
  have Borth : ∀ i,dot (v (B i)) vB=0 := by
    intro i
    refine Fin.cases ?_ vBE i
    have H := congrArg (fun x=>dot vB x) lz
    rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at H
    have H0 (i : Fin k) : l i.succ*dot vB (v (B i.succ))=0 := by rw [dot_comm vB,vBE,AwgnFieldToolkit.mul_zero]
    simp only [H0,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at H
    have L := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l 0≠0 by have V:=lp 0;grind only)
    have T := congrArg (fun u:R=>u*(1/l 0)) H
    rw [dot_comm]
    grind only
  let out : SimplexCompactCovering W W0 Z o good B s K S v ζ :=
    ⟨r,p,loc,po,cov,(fun t=>h (ζ t)),α,ap,αm,LA,la0,maj,laL,
      a,b,c,a0,aL,b0,bL,c0,cL,coeff,ext,axis,ωB,vB,ωB0,ωBL,vBL,vBmass,vBW,Borth⟩
  exact ⟨ζ,zs,out,lam,_,lamp,lamL,denP,dens⟩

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
