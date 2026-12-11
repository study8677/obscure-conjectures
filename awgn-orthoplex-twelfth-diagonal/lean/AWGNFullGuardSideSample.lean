import AWGNOriginalExteriorGuardAdvance
import AWGNPreparedDuoFullGuardNormal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

structure FullGuardSideSample {m n a h : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {Z : Nat→CentroidBlock m→Fin (n+6)→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (W0 : Fin n→Fin (n+6)→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (τ : Nat→Nat) (A : Fin a→CentroidBlock m) (E : Fin h→Fin (n+6)→R) where
  α : Nat→Fin a→R
  ap : ∀ t i,0≤α t i
  am : ∀ t,finSum (α t)=1
  Ω : R
  x : Fin (n+6)→R
  trace : ExteriorCompactTrace fr A E W0 ω v τ α Ω x
  advance : ∀ {b : Nat} (δ : Nat→Nat), StrictSteps δ →
    ∀ (D : Fin b→CentroidBlock m), (∀ i,good (D i)) → (∀ i,ω (D i)=0) →
    (∀ i j,D i≠A j) → Function.Injective D → CoordinateIndependent (fun i=>v (D i)) →
    (∀ i j,dot (E i) (v (D j))=0) →
    ∀ γ : Fin b→R,(∀ i,0<γ i) → Ω=0 →
    x=(fun j=> -(coordinates (fun i=>v (D i)) γ j)) →
    ∃ η : Nat→Nat, StrictSteps η ∧
      ∃ L' : ActivatedSimplexGuards W Z o good s K H Q S G fr
        (Fin.addCases A D) (joinVectors E (fun j=>v (D j))),
      (∀ t,L'.σ t=τ (δ (η t))) ∧
      ExteriorProbeHistory fr W0 ω v L'.σ (Fin.addCases A D) (joinVectors E (fun j=>v (D j)))

def ExteriorCompactTrace.along {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {τ : Nat→Nat} {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {α : Nat→Fin a→R} {u : R} {x : Fin d→R}
    (P : ExteriorCompactTrace fr A E W0 ω v τ α u x) (δ : Nat→Nat) (ds : StrictSteps δ) :
    ExteriorCompactTrace fr A E W0 ω v (fun t=>τ (δ t)) (fun t=>α (δ t)) u x :=
  ⟨P.block.alongPreparedFamily δ ds,limit_along_strict_steps _ _ P.limW δ ds,
    (fun j=>limit_along_strict_steps _ _ (P.limV j) δ ds),P.mass,P.orthW,P.orthE,P.polar⟩

def FullGuardSideSample.along {m n a h : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {Z : Nat→CentroidBlock m→Fin (n+6)→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {W0 : Fin n→Fin (n+6)→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {τ : Nat→Nat} {A : Fin a→CentroidBlock m} {E : Fin h→Fin (n+6)→R}
    (P : FullGuardSideSample fr W0 ω v τ A E) (δ : Nat→Nat) (ds : StrictSteps δ) :
    FullGuardSideSample fr W0 ω v (fun t=>τ (δ t)) A E :=
  ⟨fun t=>P.α (δ t),(fun t=>P.ap (δ t)),(fun t=>P.am (δ t)),P.Ω,P.x,P.trace.along δ ds,
    fun η hs=>P.advance (fun t=>δ (η t)) (strict_steps_compose_sequences δ η ds hs)⟩

set_option maxHeartbeats 15000000 in
def HistoricalCompactOn.fullGuardSideSample {m n a h : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {W0 : Fin n→Fin (n+6)→R}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin (n+6)→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (ss : StrictSteps σ) (hist : ExteriorProbeHistory fr W0 ω v L.σ A E)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (EI : CoordinateIndependent E) (EW : ∀ i j,dot (W0 i) (E j)=0)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    FullGuardSideSample fr W0 ω v (fun t=>L.σ (σ t)) A E := by
  refine ⟨fun t=>L.θ (σ t),(fun t i=>le_of_lt (L.tp (σ t) i)),(fun t=>L.tm (σ t)),
    P.weight,P.val,P.exteriorTraceSix,?_⟩
  intro b δ ds D dg dz da di DI ED γ γp wz opp
  obtain ⟨J,L',time,ext⟩ := (P.along δ ds).advance_with_exterior_guard_aggregate_six
    (strict_steps_compose_sequences σ δ ss ds) hist WL K0 sp ag ai EI EW D dg dz da di DI ED γ γp wz opp iw iv
  exact ⟨fun t=>t+J,(fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J),L',time,ext⟩

set_option maxHeartbeats 15000000 in
def SimplexCompactCovering.fullGuardSideSample {m n a h : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {W0 : Fin n→Fin (n+6)→R}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (pc : SimplexCompactCovering W W0 Z o good A s K S v id)
    (az : ∀ j,ω (A j)=0) (q : Fin a→R) (qp : ∀ i,0<q i)
    (qz : coordinates (fun i=>v (A i)) q=(fun _=>0))
    (rate : pc.weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pc))
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (j₀ : Fin a) (ix : Fin h→Fin a)
    (EI : CoordinateIndependent (fun i=>v (A (ix i))))
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    FullGuardSideSample fr W0 ω v τ A (fun i=>v (A (ix i))) := by
  refine ⟨fun t=>pc.α (τ t),(fun t i=>le_of_lt (pc.ap (τ t) i)),(fun t=>pc.am (τ t)),
    pc.weight,pc.val,pc.exteriorTraceSix τ ts sp ix (fun _=>rfl) iv iw,?_⟩
  intro b δ ds D dg dz da di DI ED γ γp wz opp
  obtain ⟨C⟩ := rate wz
  let ρ := fun t=>τ (δ t)
  have rs := strict_steps_compose_sequences τ δ ts ds
  exact advance_original_with_exterior_guard_aggregate_six pc az q qp qz wz C ρ rs WL K0 sp ag ai j₀ ix
    D dg dz da di (AwgnFieldProjection.independent_orthogonal_join _ _ EI DI ED) γ γp opp iw iv

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
