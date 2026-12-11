import AWGNOpposedHistoricalSponsorsNoReturn

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

def HistoricalGuardSponsor.ofPreparedRay {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K S : R}
    {A : Fin a→CentroidBlock m} {α : Nat→Fin a→R}
    (P : PreparedBlockCrossBudget W Z o good s K S A α)
    (ag : ∀ i,good (A i)) (ap : ∀ t i,0≤α t i) (am : ∀ t,finSum (α t)=1)
    (scale : Nat→R) (scale0 : ∀ t,0≤scale t) (scaleL : RealConverges scale 0)
    (D : Fin d→R) (c : R) (cp : 0<c)
    (x : Fin d→R) (xe : x=(fun j=> -(c*D j)))
    (xl : ∀ j,RealConverges (fun t=>scale t*orthogonalResidual (fun i=>W t (P.p i)) (P.hp t)
      (coordinates (fun i=>Z t (A i)) (α t)) j) (x j)) :
    HistoricalGuardSponsor W Z o good s K S D where
  arity := a
  atoms := A
  goodAtoms := ag
  coeff := α
  coeffNonneg := ap
  mass := am
  budget := P
  scale := scale
  scaleNonneg := scale0
  vanishes := scaleL
  radius := c
  radiusPos := cp
  rayLimit := fun j=>by rw [←congrFun xe j]; exact xl j

set_option maxHeartbeats 1200000 in
theorem HistoricalCompactOn.zeroOfOpposedAndGuardSponsor {m n d a h q : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn act W0 ω v σ) (sp : ∀ t,0<s t)
    (r : Fin q→Nat) (B : (i : Fin q)→Fin (r i)→CentroidBlock m)
    (bg : ∀ i j,good (B i j)) (bz : ∀ i j,ω (B i j)=0) (bs : ∀ i j u,B i j≠A u)
    (c : (i : Fin q)→Fin (r i)→R) (cp : ∀ i j,0<c i j)
    (cz : ∀ i,coordinates (fun j=>v (B i j)) (c i)=(fun _=>0))
    (U : Fin d→R) (D : CentroidBlock m) (dg : good D) (dz : ω D=0) (da : ∀ i,D≠A i)
    (plus : HistoricalGuardSponsor (fun t=>W (act.σ (σ t))) (fun t=>Z (act.σ (σ t))) o good
      (fun t=>s (act.σ (σ t))) K S U)
    (minus : HistoricalGuardSponsor (fun t=>W (act.σ (σ t))) (fun t=>Z (act.σ (σ t))) o good
      (fun t=>s (act.σ (σ t))) K S (fun j=> -U j))
    (guard : HistoricalGuardSponsor (fun t=>W (act.σ (σ t))) (fun t=>Z (act.σ (σ t))) o good
      (fun t=>s (act.σ (σ t))) K S (v D))
    (dp : ∀ i j,plus.atoms i≠A j) (dm : ∀ i j,minus.atoms i≠A j)
    (ds : ∀ i j,guard.atoms i≠A j)
    (span : ∀ x : Fin d→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i j,dot (v (B i j)) x=0)→dot U x=0→dot (v D) x=0→x=(fun _=>0)) :
    P.val=(fun _=>0) ∧ P.weight=1 ∧
    ∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W (act.σ (σ t)) (P.block.p i)) (P.block.hp t)
      (coordinates (fun i=>Z (act.σ (σ t)) (A i)) (act.θ (σ t))) j) 0 := by
  have z := span P.val P.orthW P.orthE
    (fun i=>P.orthogonalPositiveCore (B i) (bg i) (bz i) (bs i) (c i) (cp i) (cz i))
    (P.noReturnFromOpposedSponsors sp U plus minus dp dm)
    (P.noReturnFromSponsor sp (v D) guard ds (P.polar D dg da dz))
  have w := P.mass
  have e : coordSize (fun _ : Fin d=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
  rw [z,e,AwgnFieldToolkit.add_zero] at w
  have wp : 0<P.weight := by rw [w];grind only
  refine ⟨z,w,fun j=>?_⟩
  have out := recovery_limit_when_weight_positive _ _ _ _ wp P.limW (P.limV j)
  have h : P.val j/P.weight=0 := by rw [congrFun z j,w];grind only
  rwa [h] at out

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
