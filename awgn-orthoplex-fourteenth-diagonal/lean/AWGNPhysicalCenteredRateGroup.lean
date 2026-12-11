import AWGNPhysicalFlatCenteredGroup
import AWGNTwoHistoryCompactAlignment
import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos)
open AwgnBisection (StrictSteps)

structure PhysicalCenteredRateGroup {m n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin (a+1)→CentroidBlock m) (s : Nat→R) (K H Q S G : R)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G) where
  α : Nat→Fin (a+1)→R
  ap : ∀ t i,0<α t i
  am : ∀ t,finSum (α t)=1
  w : Nat→R
  wp : ∀ t,0<w t
  wz : RealConverges w 0
  head : Fin d→R
  own : Nat→Fin d→R
  ownL : ∀ j,RealConverges (fun t=>w t*own t j) (head j)
  macroL : ∀ j,RealConverges (fun t=>w t*coordinates
    (fun i=>orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i))) (α t) j) (head j)
  within : ∀ i j,RealConverges (fun t=>s t*s t*
    zeroSelfDeficit (fun i=>Z t (A i)) K i j*α t j/α t i) 0
  room : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0

def PhysicalFlatCenteredGroup.rateGroup {m n a d : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin (a+1)→CentroidBlock m} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {v : CentroidBlock m→Fin d→R}
    (P : PhysicalFlatCenteredGroup W Z o good A s K H Q S G fr v) :
    PhysicalCenteredRateGroup W Z o good A s K H Q S G fr :=
  ⟨P.α,P.ap,P.am,P.w,P.wp,P.wz,P.head,P.own,P.ownL,P.macroL,P.within,P.room⟩

set_option maxHeartbeats 14000000 in
noncomputable def HistoricalCompactOn.centeredRateGroup {m n d a e : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin d→R}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L W0 ω v σ)
    (xz : X.weight=0) :
    let τ := fun t=>L.σ (σ t)
    let ts := strict_steps_compose_sequences L.σ σ L.ss ss
    PhysicalCenteredRateGroup (fun t=>W (τ t)) (fun t=>Z (τ t)) o good A (fun t=>s (τ t)) K H Q S G
      (physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr) := by
  intro τ ts
  let W' := fun t=>W (τ t)
  let Z' := fun t=>Z (τ t)
  let α := fun t=>L.θ (σ t)
  let U := fun t=>coordinates (fun i=>Z' t (A i)) (α t)
  let own := fun t=>orthogonalResidual (fun i=>W' t (X.block.p i)) (X.block.hp t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>own t) 0
  let G' := fun t=>orthogonalResidual (W' t) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t)
  let γ := fun t=>L.g (σ t)
  have wz : RealConverges w 0 := xz ▸ X.limW
  have wp t : 0<w t := compact_weight_positive _ _
  have xn : ∃ j,X.val j≠0 := by
    apply Classical.byContradiction
    intro no
    have eq : X.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    have mass := X.mass
    rw [eq,xz] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  let u := Classical.choose xn
  have nu := Classical.choose_spec xn
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>G' t u) γ w (X.val u) nu wp
    (limit_along_strict_steps _ _ (L.small u) σ ss) (X.global u)
  refine ⟨α,(fun t=>L.tp (σ t)),(fun t=>L.tm (σ t)),w,wp,wz,X.val,own,X.limV,?_,?_,?_⟩
  · intro j
    have eq t : coordinates (fun i=>orthogonalResidual (W' t) (fr.2.2.2.2.2.2.2.1 (τ t)) (Z' t (A i))) (α t) j=G' t j := by
      change _=G' t j
      unfold G' U
      rw [weighted_projection_residual_commute]
    change RealConverges (fun t=>w t*coordinates (fun i=>orthogonalResidual (W' t) (fr.2.2.2.2.2.2.2.1 (τ t)) (Z' t (A i))) (α t) j) (X.val j)
    simp only [eq]
    exact X.global j
  · intro i j
    exact limit_along_strict_steps _ _ (L.rate i j) σ ss
  · intro i
    have h := limit_mul _ _ _ _ (limit_along_strict_steps _ _ (L.sr i) σ ss) gap
    have eq t : (s (τ t)/(γ t*α t i))*(γ t/w t)=s (τ t)/(w t*α t i) := by
      have g : 0<γ t := L.gp (σ t)
      have k := wp t
      have a : 0<α t i := L.tp (σ t) i
      have nh : γ t*α t i≠0 := by have p:=mul_pos g a;grind only
      have nk : w t*α t i≠0 := by have p:=mul_pos k a;grind only
      have E := AwgnFieldToolkit.div_mul_cancel (a:=s (τ t)) nh
      have F := AwgnFieldToolkit.div_mul_cancel (a:=s (τ t)) nk
      have Q := AwgnFieldToolkit.div_mul_cancel (a:=γ t) (show w t≠0 by grind only)
      have D := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nk
      grind only
    have h' : RealConverges (fun t=>(s (τ t)/(γ t*α t i))*(γ t/w t)) ((0:R)*0) := h
    simpa only [eq,AwgnFieldToolkit.zero_mul] using h'

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
