import AWGNTenthOneFreeCompactLane
import AWGNPreparedBoundedCrossTarget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14000000 in
theorem TwoPairsThreeRegularDivergentPacket.absorb_historical_last_free_guard {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (r : Fin 2) (H : ThreeGuardPreparedMacro P r)
    (σ : Nat→Nat) (ss : StrictSteps σ) (l : Fin 3) (hl : ∀ i,H.pick i≠l)
    (c : R) (cp : 0<c)
    (B : PreparedBlockCrossBudget (fun t=>P.W (H.ρ (σ t))) (fun t=>Z (H.ρ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.ρ (σ t))) K P.Sa H.A (fun t=>H.α (σ t))) :
    let ψ := fun t=>H.ρ (σ t)
    let A' : Fin (H.a+1)→CentroidBlock m := Fin.addCases (m:=H.a) (n:=1) H.A (fun _=>L.D l)
    let E' := joinVectors H.E (fun _ : Fin 1=>v (L.D l))
    let Y := fun t=>coordinates (fun i=>Z (ψ t) (H.A i)) (H.α (σ t))
    let Q := fun t=>orthogonalResidual (fun i=>P.W (ψ t) (B.p i)) (B.hp t) (Y t)
    let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    let norm := fun t (x : Fin (n+5)→R)=>orthogonalResidual (P.W (ψ t)) (P.frame.2.2.2.2.2.2.2.1 (ψ t)) x
    let x := fun j=> -(c*v (L.D l) j)
    RealConverges κ 0 →
    (∀ j,RealConverges (fun t=>κ t*Q t j) (x j)) →
    (∀ j,RealConverges (fun t=>κ t*norm t (Y t) j) (x j)) →
    ∃ J : Nat,∃ θ : Nat→Fin (H.a+1)→R,(∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (ψ (t+J))*s (ψ (t+J))*
        zeroSelfDeficit (fun k=>Z (ψ (t+J)) (A' k)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (E' i) (norm (t+J) (coordinates (fun j=>Z (ψ (t+J)) (A' j)) (θ t)))=0) := by
  intro ψ A' E' Y Q κ norm x wL xL xG
  have da : ∀ j,L.D l≠H.A j := H.dis _ (L.ad l r) (fun i e=>hl i (L.di e).symm)
  have xNZ : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro N
    have X : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>N ⟨j,e⟩))
    have V : v (L.D l)=(fun _=>0) := by
      funext j
      have E := congrFun X j
      change -(c*v (L.D l) j)=0 at E
      have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
      have T := congrArg (fun g:R=>g*(1/c)) E
      grind only
    have H := L.dp l
    rw [V,AwgnFieldProjection.dot_zero_right] at H
    grind only
  obtain ⟨k,nz⟩ := xNZ
  have M := fun (f : Nat→R) (a : R) (h : RealConverges f a)=>limit_along_strict_steps f a h σ ss
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>norm t (Y t) k) (fun t=>H.g (σ t)) κ _ nz
    (fun _=>compact_weight_positive _ _) (M _ _ (H.small k)) (xG k)
  have room i j : ∃ D:R,0≤D ∧ ∃ N,∀ t,N≤t→realAbs (H.Cal (σ t) i j/(H.g (σ t)*H.α (σ t) j))≤D := by
    obtain ⟨D,D0,N,hn⟩ := H.cRoom i j
    exact ⟨D,D0,N,fun t h=>hn _ (Nat.le_trans h (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  have hist i j (ne : i≠j) := (H.hist i j ne).elim
    (fun h=>Or.inl (nested_pair_coarse_along_steps _ _ _ _ _ σ ss h))
    (fun h=>Or.inr (nested_directed_sharp_along_steps _ _ _ _ σ ss h))
  have hs : StrictSteps ψ := strict_steps_compose_sequences H.ρ σ H.ps ss
  let take := fun _ : Fin 1=>l
  let coeff := fun _ : Fin 1=>c
  have eq : (fun j=> -(coordinates (fun i=>v (L.D (take i))) coeff j))=x := by
    funext j
    simp only [AwgnFieldProjection.coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,take,coeff,x]
  obtain ⟨J,θ,θp,θm,rate,probe,_⟩ := P.absorb_history_support K0 sp ψ hs H.A H.ag H.ai take
    (fun _ _ _=>Subsingleton.elim _ _) (fun _=>da) H.E H.eInd H.eW (fun i _=>H.eFree l hl i)
    (fun t=>H.α (σ t)) (fun t=>H.ap (σ t)) (fun t=>H.am (σ t)) (fun t=>H.g (σ t)) (fun t=>H.gp (σ t))
    (fun t=>H.Cal (σ t)) Q coeff (fun _=>cp) gap (fun i=>M _ _ (H.sr i)) hist room
    (fun i j=>M _ _ (H.cL i j)) wL (fun j=>by rw [eq];exact xL j) (fun j=>by rw [eq];exact xG j)
    (fun _=>B.external_relative (L.D l) (L.dm l) da)
  exact ⟨J,θ,θp,θm,rate,probe⟩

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
