import AWGNPhysicalSimplexFullNormalizer
import AWGNPhysicalPairFullDensityRoom
import AWGNPhysicalDualPairNormalizer
import AWGNSimplexCoveringPairAdapterFive
import AWGNStableThreeReferenceBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum dot)
open AwgnFieldToolkit (le_of_lt)

theorem physical_convex_entry_at_most_one {a : Nat} (α : Fin a→R) (a0 : ∀ i,0≤α i) (am : finSum α=1) (i : Fin a) :
    α i≤1 := by
  let f : Fin a→R := fun j=>if j=i then α j else 0
  have sm := AwgnFieldProjection.finSum_le f α (fun j=>by
    unfold f
    split
    · exact AwgnFieldToolkit.le_refl
    · exact a0 j)
  rwa [show finSum f=α i from AwgnFieldProjection.finSum_single α i,am] at sm

theorem convex_inverse_fine_to_coarse_room {a : Nat}
    (I α : Nat→Fin a→R) (w : Nat→R) (wp : ∀ t,0<w t)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (fine : ∀ i,RealConverges (fun t=>I t i/(w t*α t i)) 0) :
    ∀ i,RealConverges (fun t=>I t i/w t) 0 := by
  intro i
  have L := vanishing_times_eventually_bounded_nonnegative (fun t=>I t i/(w t*α t i)) (fun t=>α t i)
    1 (by grind only) (fine i) ⟨0,fun t _=>⟨le_of_lt (ap t i),
      physical_convex_entry_at_most_one _ (fun j=>le_of_lt (ap t j)) (am t) i⟩⟩
  have E t : I t i/(w t*α t i)*α t i=I t i/w t := by
    have P:=AwgnFieldToolkit.mul_pos (wp t) (ap t i)
    have wk : w t≠0 := by have H:=wp t;grind only
    have C:=AwgnFieldToolkit.div_mul_cancel (a:=I t i) (show w t*α t i≠0 by grind only)
    have W:=AwgnFieldToolkit.div_mul_cancel (a:=I t i) wk
    have Inv:=AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) wk
    have zero : (I t i/(w t*α t i)*α t i-I t i/w t)*w t=0 := by grind only
    have Q := congrArg (fun z:R=>z*(1/w t)) zero
    grind only
  simpa only [E] using L

structure CenteredSimplexPhysicalRates {m n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (s : Nat→R) (K H Q S G : R)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (v : CentroidBlock m→Fin d→R) (pk : SimplexCompactCovering W W0 Z o good A s K S v id) where
  w : Nat→R
  wp : ∀ t,0<w t
  wl : RealConverges w pk.weight
  ownMacroL : ∀ j,RealConverges (fun t=>w t*orthogonalResidual (fun i=>W t (pk.p i)) (pk.h t)
      (coordinates (fun i=>Z t (A i)) (pk.α t)) j) (pk.val j)
  macroL : ∀ j,RealConverges (fun t=>w t*coordinates (fun i=>orthogonalResidual (W t)
      (fr.2.2.2.2.2.2.2.1 t) (Z t (A i))) (pk.α t) j) (pk.val j)
  rawScaledL : ∀ i j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0 *
    orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i)) j) (v (A i) j)
  coarse : ∀ i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0/w t) 0
  fine : ∀ i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0/(w t*pk.α t i)) 0
  scaleRoom : ∀ i,RealConverges (fun t=>s t/(w t*pk.α t i)) 0

theorem physical_covering_val_nonzero_of_weight_zero {m n a d : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin a→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin d→R} {τ : Nat→Nat}
    (pk : SimplexCompactCovering W W0 Z o good A s K S v τ)
    (wz : pk.weight=0) : ∃ j,pk.val j≠0 := by
  classical
  by_cases H : ∃ j,pk.val j≠0
  · exact H
  · exfalso
    have V : pk.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
    have B := pk.mass
    rw [wz,V] at B
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at B
    grind only

set_option maxHeartbeats 6500000 in
theorem physical_divergent_density_simplex_centered_rates {m n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (v : CentroidBlock m→Fin d→R) (pk : SimplexCompactCovering W W0 Z o good A s K S v id)
    (wz : pk.weight=0)
    (lam : Nat→Fin (a+1)→R) (l : Fin (a+1)→R) (den : Nat→R)
    (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (pp : ∀ t i,0<lam t i) (dp : ∀ t,0<den t)
    (ll : ∀ i,RealConverges (fun t=>lam t i) (l i)) :
    let I := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0
    (∀ t i,pk.α t i=lam t i*I t i/den t) →
    (∀ i j,RealConverges (fun t=>I t i*Z t (A i) j) (v (A i) j)) →
    Nonempty (CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pk) := by
  intro I eq vl
  let P := fun t=>orthogonalResidual (fun j=>W t (pk.p j)) (pk.h t)
    (coordinates (fun i=>Z t (A i)) (pk.α t))
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  have wp t : 0<w t := compact_weight_positive _ _
  obtain ⟨aL,_,mL,fine,room,_⟩ := physical_simplex_full_normalizer W W0 WL Z o good s K H Q S G fr pk.p pk.h
    A (A 0) ag (ag 0) pk.α lam den w dp wp (fun i=>v (A i)) pk.val (v (A 0)) l lp ll pp lm lz
    (physical_covering_val_nonzero_of_weight_zero pk wz) pk.Wval eq vl (vl 0) pk.valL
  exact ⟨⟨w,wp,pk.weightL,pk.valL,mL,aL,convex_inverse_fine_to_coarse_room I pk.α w wp pk.ap pk.am fine,fine,room⟩⟩

set_option maxHeartbeats 8500000 in
theorem physical_divergent_pair_centered_rates_five {m n : Nat}
    (W : Nat→Fin n→Fin (n+5)→R) (W0 : Fin n→Fin (n+5)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+5)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (v : CentroidBlock m→Fin (n+5)→R) (p : PairCoveringCompactOnFive W W0 Z o good A s K S v id)
    (wz : p.weight=0) (c : R) (cp : 0<c)
    (opp : ∀ j,v (A 1) j= -(c*v (A 0) j)) (ep : 0<dot (v (A 0)) (v (A 0))) :
    let I := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0
    (∀ i j,RealConverges (fun t=>I t i*Z t (A i) j) (v (A i) j)) →
    Nonempty (CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v
      (simplex_covering_from_opposite_pair_five p c opp)) := by
  intro I vl
  let pk := simplex_covering_from_opposite_pair_five p c opp
  let P := fun t=>orthogonalResidual (fun j=>W t (p.p j)) (p.h t)
    (coordinates (fun i=>Z t (A i)) (p.α t))
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  have wp t : 0<w t := compact_weight_positive _ _
  have wz' : pk.weight=0 := wz
  have mNZ : ∃ j,p.val j≠0 := physical_covering_val_nonzero_of_weight_zero pk wz'
  obtain ⟨mL,aL,fine,_⟩ := physical_opposite_pair_full_density_room W W0 WL Z o good s K H Q S G fr
    A ag p.p p.h p.α p.ap p.am w wp (fun i=>v (A i)) p.val mNZ p.Wval c cp opp ep p.side p.sideL vl p.valL p.sideOrth
  have full := physical_opposite_pair_full_normalizer W W0 WL Z o good s K H Q S G fr
    A ag p.p p.h p.α p.ap p.am w wp (fun i=>v (A i)) p.val mNZ p.Wval c cp opp ep p.side p.sideL vl p.valL p.sideOrth
  exact ⟨⟨w,wp,p.weightL,p.valL,mL,aL,convex_inverse_fine_to_coarse_room I p.α w wp p.ap p.am fine,fine,full.2.2.1⟩⟩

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
