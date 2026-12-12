import AWGNPhysicalPrecalibratedFamilyActivationSeven
import AWGNActivatedHistoryExactSample
import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates)
open AwgnFieldToolkit (mul_pos div_mul_cancel)
open AwgnBisection (StrictSteps)

noncomputable def HistoricalCompactOn.flatScale {m n d a e : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {σ : Nat→Nat} (X : HistoricalCompactOn L W0 ω v σ) (t : Nat) : R :=
  let τ := L.σ (σ t)
  compactSiteWeight (fun _ : Fin 1=>orthogonalResidual (fun i=>W τ (X.block.p i)) (X.block.hp t)
    (coordinates (fun i=>Z τ (A i)) (L.θ (σ t)))) 0

set_option maxHeartbeats 18000000 in
theorem HistoricalCompactOn.flatRoom {m n d a e : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {σ : Nat→Nat} (X : HistoricalCompactOn L W0 ω v σ) (ss : StrictSteps σ) (xz : X.weight=0) :
    let τ := fun t=>L.σ (σ t)
    let w := X.flatScale
    (∀ i,RealConverges (fun t=>s (τ t)/(w t*L.θ (σ t) i)) 0) ∧
    (∀ i j,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (L.Cal (σ t) i j/(w t*L.θ (σ t) j))≤M) := by
  intro τ w
  have nz : ∃ j,X.val j≠0 := by
    apply Classical.byContradiction
    intro no
    have h : X.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun ne=>no ⟨j,ne⟩))
    have m := X.mass
    rw [h,xz] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  obtain ⟨j,nj⟩ := nz
  let g := fun t=>L.g (σ t)
  have wp t : 0<w t := compact_weight_positive _ _
  have gp t : 0<g t := L.gp (σ t)
  have gap : RealConverges (fun t=>g t/w t) 0 :=
    vanishing_to_nonzero_scale_ratio (fun t=>orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t))
      (coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t))) j) g w (X.val j) nj wp
      (limit_along_strict_steps _ _ (L.small j) σ ss) (X.global j)
  constructor
  · intro i
    have h := limit_mul _ _ _ _ (limit_along_strict_steps _ _ (L.sr i) σ ss) gap
    have q t : s (τ t)/(g t*L.θ (σ t) i)*(g t/w t)=s (τ t)/(w t*L.θ (σ t) i) := by
      have a := L.tp (σ t) i
      have ng : g t*L.θ (σ t) i≠0 := by have p:=mul_pos (gp t) a;grind only
      have nw : w t*L.θ (σ t) i≠0 := by have p:=mul_pos (wp t) a;grind only
      have sz := div_mul_cancel (a:=s (τ t)) ng
      have sw := div_mul_cancel (a:=s (τ t)) nw
      have w0 : w t≠0 := by have p:=wp t;grind only
      have v := div_mul_cancel (a:=g t) w0
      grind only
    change RealConverges (fun t=>s (τ t)/(g t*L.θ (σ t) i)*(g t/w t)) ((0:R)*0) at h
    simpa only [q,AwgnFieldToolkit.zero_mul] using h
  · have bd i j : ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (L.Cal (σ t) i j/(g t*L.θ (σ t) j))≤M := by
      obtain ⟨M,mp,N,hh⟩ := L.cRoom i j
      exact ⟨M,mp,N,fun t ht=>hh (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
    intro i j
    have h := many_atom_signed_room_refine (fun t=>L.Cal (σ t)) g w (fun t=>L.θ (σ t))
      gp wp (fun t=>L.tp (σ t)) gap bd i j
    exact ⟨2,by grind only,h.2⟩

noncomputable def HistoricalCompactOn.toFlatMacro {m n d a e : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {σ : Nat→Nat} (X : HistoricalCompactOn L W0 ω v σ) (ss : StrictSteps σ) (z : X.weight=0) :
    let τ := fun t=>L.σ (σ t)
    let ts := strict_steps_compose_sequences L.σ σ L.ss ss
    PhysicalFlatMacroGroup (fun t=>W (τ t)) (fun t=>Z (τ t)) o good A (fun t=>s (τ t)) K H Q S G
      (physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr) := by
  intro τ ts
  refine ⟨(fun t=>L.θ (σ t)),(fun t=>L.tp (σ t)),(fun t=>L.tm (σ t)),X.flatScale,
    (fun _=>compact_weight_positive _ _),z ▸ X.limW,X.val,
    (fun t=>orthogonalResidual (fun i=>W (τ t) (X.block.p i)) (X.block.hp t)
      (coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t)))),X.limV,?_,?_,(X.flatRoom ss z).1⟩
  · intro j
    simpa only [HistoricalCompactOn.flatScale,weighted_projection_residual_commute,τ] using X.global j
  · intro i j
    exact limit_along_strict_steps _ _ (L.rate i j) σ ss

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
