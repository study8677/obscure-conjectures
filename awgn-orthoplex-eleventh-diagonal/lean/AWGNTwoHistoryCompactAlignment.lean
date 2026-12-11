import AWGNTenthAlignedDisjointGuardActivation
import AWGNTenthBothDivergentPreparedLane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

structure HistoricalCompactOn {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (W0 : Fin n→Fin d→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (σ : Nat→Nat) where
  weight : R
  val : Fin d→R
  block : PreparedBlockCrossBudget (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o good
        (fun t=>s (L.σ (σ t))) K S A (fun t=>L.θ (σ t))
  limW : let res := fun t=>orthogonalResidual (fun i=>W (L.σ (σ t)) (block.p i)) (block.hp t)
          (coordinates (fun i=>Z (L.σ (σ t)) (A i)) (L.θ (σ t)))
    RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0) weight
  limV : let res := fun t=>orthogonalResidual (fun i=>W (L.σ (σ t)) (block.p i)) (block.hp t)
          (coordinates (fun i=>Z (L.σ (σ t)) (A i)) (L.θ (σ t)))
    ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0*res t j) (val j)
  global : let U := fun t=>coordinates (fun i=>Z (L.σ (σ t)) (A i)) (L.θ (σ t))
    let res := fun t=>orthogonalResidual (fun i=>W (L.σ (σ t)) (block.p i)) (block.hp t) (U t)
    ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0*
      orthogonalResidual (W (L.σ (σ t))) (fr.2.2.2.2.2.2.2.1 (L.σ (σ t))) (U t) j) (val j)
  mass : weight+coordSize val=1
  orthW : ∀ i,dot (W0 i) val=0
  orthE : ∀ i,dot (E i) val=0
  polar : ∀ D,good D→(∀ i,D≠A i)→ω D=0→dot (v D) val≤0

set_option maxHeartbeats 16000000 in
theorem ActivatedSimplexGuards.compactOn_some {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (ag : ∀ i,good (A i)) (ai : Function.Injective A) (sp : ∀ t,0<s t)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ Nonempty (HistoricalCompactOn L W0 ω v σ) := by
  let W' := fun t=>W (L.σ t)
  let Z' := fun t=>Z (L.σ t)
  let s' := fun t=>s (L.σ t)
  let fr' := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G L.σ L.ss fr
  let LL := fun (x : Nat→R) (c : R) (h : RealConverges x c)=>limit_along_strict_steps x c h L.σ L.ss
  obtain ⟨_,owner,loc,po,oi,co,_,hp⟩ := selected_union_owner_frame W' fr'.2.2.2.2.2.2.2.1 o A
    (fun u : Fin 0=>Fin.elim0 u) (fun u=>Fin.elim0 u)
  obtain ⟨σ,ss,Ω,x,wL,xL,xG,xM,xW,xE,pol,P,eq⟩ := compact_prepared_merge_without_opponent W' W0
    (fun i j=>LL _ _ (WL i j)) Z' o good s' K H Q S G (fun t=>sp (L.σ t)) fr' A ag (fun _ _ h=>ai h)
    owner loc oi po co hp L.θ L.tp L.tm L.rate E v ω L.probe (fun D g=>LL _ _ (iw D g)) (fun D g j=>LL _ _ (iv D g j))
  let U := fun t=>coordinates (fun i=>Z (L.σ (σ t)) (A i)) (L.θ (σ t))
  let res := fun t=>orthogonalResidual (fun i=>W (L.σ (σ t)) (P.p i)) (P.hp t) (U t)
  let res0 := fun t=>orthogonalResidual (fun i=>W (L.σ (σ t)) (owner i)) (hp (σ t)) (U t)
  have re : res=res0 := funext eq
  refine ⟨σ,ss,⟨⟨Ω,x,P,?_,?_,?_,xM,xW,xE,pol⟩⟩⟩
  · change RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0) Ω
    rw [re]
    exact wL
  · change ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0*res t j) (x j)
    rw [re]
    exact xL
  · change ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0*
      orthogonalResidual (W (L.σ (σ t))) (fr.2.2.2.2.2.2.2.1 (L.σ (σ t))) (U t) j) (x j)
    rw [re]
    exact xG


def HistoricalCompactOn.along {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (δ : Nat→Nat) (ds : StrictSteps δ) :
    HistoricalCompactOn L W0 ω v (fun t=>σ (δ t)) :=
  ⟨P.weight,P.val,P.block.along δ ds,
    limit_along_strict_steps _ _ P.limW δ ds,
    (fun j=>limit_along_strict_steps _ _ (P.limV j) δ ds),
    (fun j=>limit_along_strict_steps _ _ (P.global j) δ ds),
    P.mass,P.orthW,P.orthE,P.polar⟩

def HistoricalCompactOn.unbase {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {σ δ : Nat→Nat} (ss : StrictSteps σ)
    (P : HistoricalCompactOn (L.along σ ss) W0 ω v δ) :
    HistoricalCompactOn L W0 ω v (fun t=>σ (δ t)) :=
  ⟨P.weight,P.val,P.block,P.limW,P.limV,P.global,P.mass,P.orthW,P.orthE,P.polar⟩

theorem two_histories_compact_on_common_tail {m n d a b h k : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin h→Fin d→R} {F : Fin k→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (R' : ActivatedSimplexGuards W Z o good s K H Q S G fr B F)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (bg : ∀ i,good (B i)) (bi : Function.Injective B) (sp : ∀ t,0<s t)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ Nonempty (HistoricalCompactOn L W0 ω v σ) ∧
      Nonempty (HistoricalCompactOn R' W0 ω v σ) := by
  obtain ⟨σ,ss,⟨P⟩⟩ := L.compactOn_some WL ag ai sp ω v iw iv
  obtain ⟨δ,ds,⟨Q⟩⟩ := (R'.along σ ss).compactOn_some WL bg bi sp ω v iw iv
  exact ⟨fun t=>σ (δ t),strict_steps_compose_sequences σ δ ss ds,⟨P.along δ ds⟩,⟨Q.unbase ss⟩⟩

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
