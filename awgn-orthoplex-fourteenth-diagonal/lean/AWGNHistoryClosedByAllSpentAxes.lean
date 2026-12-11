import AWGNPreparedSponsorNoReturn

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

set_option maxHeartbeats 11000000 in
theorem HistoricalCompactOn.zeroOfConsumedSpan {m n d a h k g : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (sp : ∀ t,0<s t)
    (arity : Fin k→Nat) (B : (i : Fin k)→Fin (arity i)→CentroidBlock m)
    (bg : ∀ i j,good (B i j)) (bz : ∀ i j,ω (B i j)=0) (bs : ∀ i j u,B i j≠A u)
    (β : (i : Fin k)→Fin (arity i)→R) (bp : ∀ i j,0<β i j)
    (bd : ∀ i,coordinates (fun j=>v (B i j)) (β i)=(fun _=>0))
    (D : Fin g→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0) (ds : ∀ i j,D i≠A j)
    (sponsor : ∀ i,HistoricalGuardSponsor (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o good
      (fun t=>s (L.σ (σ t))) K S (v (D i)))
    (spSep : ∀ i j u,(sponsor i).atoms j≠A u)
    (span : ∀ x : Fin d→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i j,dot (v (B i j)) x=0)→(∀ i,dot (v (D i)) x=0)→x=(fun _=>0)) :
    P.val=(fun _=>0) ∧ P.weight=1 ∧
    ∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W (L.σ (σ t)) (P.block.p i)) (P.block.hp t)
      (coordinates (fun i=>Z (L.σ (σ t)) (A i)) (L.θ (σ t))) j) 0 := by
  have z := span P.val P.orthW P.orthE
    (fun i=>P.orthogonalPositiveCore (B i) (bg i) (bz i) (bs i) (β i) (bp i) (bd i))
    (fun i=>P.noReturnFromSponsor sp (v (D i)) (sponsor i) (spSep i) (P.polar _ (dg i) (ds i) (dz i)))
  have w := P.mass
  have e : coordSize (fun _ : Fin d=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
  rw [z,e,AwgnFieldToolkit.add_zero] at w
  have wp : 0<P.weight := by rw [w];grind only
  refine ⟨z,w,fun j=>?_⟩
  have out := recovery_limit_when_weight_positive _ _ _ _ wp P.limW (P.limV j)
  have eq : P.val j/P.weight=0 := by rw [congrFun z j,w];grind only
  rwa [eq] at out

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
