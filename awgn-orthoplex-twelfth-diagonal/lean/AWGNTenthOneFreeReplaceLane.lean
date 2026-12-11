import AWGNTenthOneFreeTargetWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19500000 in
theorem TwoPairsThreeRegularDivergentPacket.replace_divergent_free_guard_lane {m n f b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (r q : Fin 2) (rq : r≠q) (zq : (P.pk q).weight=0)
    (H : ThreeGuardPreparedMacro P r) (σ : Nat→Nat) (ss : StrictSteps σ)
    (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l)
    (hi : ∃ k,H.pick k=i) (hj : ∀ k,H.pick k≠j) (hl : ∀ k,H.pick k≠l)
    (c co : R) (cp : 0<c) (cop : 0<co)
    (eq : ∀ t,(P.pk q).val t= -(co*v (L.D j) t))
    (C : PreparedBlockCrossBudget (fun t=>P.W (H.ρ (σ t))) (fun t=>Z (H.ρ (σ t))) P.o
      (fun D=>D∈base) (fun t=>s (H.ρ (σ t))) K P.Sa H.A (fun t=>H.α (σ t)))
    (B : Fin b→CentroidBlock m) (bp : 0<b) (bg : ∀ k,B k∈base)
    (ba : ∀ k u,B k≠H.A u) (bl : ∀ k,B k≠L.D l)
    (fg : ∀ k,F k∈base) (fa : ∀ k u,F k≠H.A u) (fl : ∀ k,F k≠L.D l) (fb : ∀ k u,F k≠B u)
    (β : Nat→Fin b→R) (β0 : ∀ t k,0≤β t k) (βm : ∀ t,finSum (β t)=1)
    (D : PreparedBlockCrossBudget (fun t=>P.W (H.ρ (σ t))) (fun t=>Z (H.ρ (σ t))) P.o
      (fun D=>D∈base) (fun t=>s (H.ρ (σ t))) K P.Sa B β)
    (z : Fin (n+5)→R) (zRay : ∃ e:R,0≤e ∧ ∀ k,z k= -(e*v (L.D l) k))
    (yRay : ∀ a,∃ e:R,0≤e ∧ ∀ k,y a k= -(e*v (L.D l) k)) :
    let ψ := fun t=>H.ρ (σ t)
    let U := fun t=>coordinates (fun i=>Z (ψ t) (H.A i)) (H.α (σ t))
    let Q := fun t=>orthogonalResidual (fun i=>P.W (ψ t) (C.p i)) (C.hp t) (U t)
    let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    let norm := fun t (x : Fin (n+5)→R)=>orthogonalResidual (P.W (ψ t)) (P.frame.2.2.2.2.2.2.2.1 (ψ t)) x
    let x := fun k=> -(c*v (L.D l) k)
    RealConverges κ 0 →
    (∀ k,RealConverges (fun t=>κ t*Q t k) (x k)) →
    (∀ k,RealConverges (fun t=>κ t*norm t (U t) k) (x k)) →
    (∀ k,RealConverges (fun t=>orthogonalResidual (fun i=>P.W (ψ t) (D.p i)) (D.hp t)
      (coordinates (fun i=>Z (ψ t) (B i)) (β t)) k) (z k)) →
    Nonempty (TwoMacroTargetWitness base Z F) := by
  intro ψ U Q κ norm x wL xL xG zL
  obtain ⟨J,θ,tp,tm,rate,probe⟩ := P.absorb_historical_last_free_guard K0 sp r H σ ss l hl c cp C wL xL xG
  let A : Fin (H.a+1)→CentroidBlock m := Fin.addCases (m:=H.a) (n:=1) H.A (fun _=>L.D l)
  let ρ := fun t=>ψ (t+J)
  have ψs : StrictSteps ψ := strict_steps_compose_sequences H.ρ σ H.ps ss
  have rs : StrictSteps ρ := strict_steps_compose_sequences ψ (fun t=>t+J) ψs
    (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J)
  have da : ∀ u,L.D l≠H.A u := H.dis _ (L.ad l r) (fun k e=>hl k (L.di e).symm)
  obtain ⟨τ,ts,⟨P1⟩⟩ := P.last_free_guard_terminal_preparation sp r q rq zq H i j l ij il jl hi hj co cop eq
    ρ rs θ tp tm rate probe da
  let μ := fun t=>τ t+J
  have ms : StrictSteps μ := fun t=>Nat.add_lt_add_right (ts t) J
  let ξ := fun t=>ρ (τ t)
  have xs : StrictSteps ξ := strict_steps_compose_sequences ρ τ rs ts
  have ag a : A a∈base := Fin.addCases (motive:=fun a=>A a∈base)
    (fun k=>by simpa only [A,Fin.addCases_left] using H.ag k)
    (fun _=>by simpa only [A,Fin.addCases_right] using L.dm l) a
  have neq E (h : ∀ u,E≠H.A u) (hl : E≠L.D l) : ∀ u,E≠A u := Fin.addCases (motive:=fun u=>E≠A u)
    (fun k=>by simpa only [A,Fin.addCases_left] using h k)
    (fun _=>by simpa only [A,Fin.addCases_right] using hl)
  have zr : ∃ e:R,0≤e ∧ ∀ k,(0:R)= -(e*v (L.D l) k) := ⟨0,AwgnFieldToolkit.le_refl,fun _=>by grind only⟩
  have targets := two_prepared_common_ray_targets (fun t=>P.W (ξ t)) (fun t=>Z (ξ t)) P.o
    (fun D=>D∈base) (fun t=>s (ξ t)) K P.Sa (fun t=>sp (ξ t)) A B F bg fg
    (fun k=>neq _ (ba k) (bl k)) (fun k=>neq _ (fa k) (fl k)) fb
    (fun t=>θ (τ t)) (fun t=>β (μ t)) (fun t=>β0 (μ t)) (fun t=>βm (μ t))
    P1.asPrepared (D.along μ ms) (v (L.D l)) (le_of_lt (L.dp l)) (fun _=>0) z y
    zr zRay yRay P1.simpZero (fun k=>limit_along_strict_steps _ _ (zL k) μ ms)
    (fun i k=>limit_along_strict_steps _ _ (P.yf i k) ξ xs)
  exact ⟨⟨ξ,xs,H.a+1,b,A,B,by omega,bp,ag,bg,(fun k=>neq _ (ba k) (bl k)),
    (fun k=>neq _ (fa k) (fl k)),fb,(fun t=>θ (τ t)),(fun t=>β (μ t)),(fun t i=>le_of_lt (tp (τ t) i)),
    (fun t=>β0 (μ t)),(fun t=>tm (τ t)),(fun t=>βm (μ t)),targets⟩⟩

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
