import AWGNTwelfthRankThreeOpposedHeadGuardStage
import AWGNTwelfthRankThreeOpposedFirstGuardCompactLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors)
open AwgnBisection (StrictSteps)

structure RankThreeHeadAfterOneGuardPacket {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (d : Fin B.b) where
  act :
    let ρ := fun t=>R0.σ t+H.J
    let rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
    let good := fun D=>D∈base
    let Wρ := fun t=>P.W (ρ t)
    let Zρ := fun t=>Z (ρ t)
    let sρ := fun t=>s (ρ t)
    let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
    ActivatedSimplexGuards Wρ Zρ P.o good sρ K P.H P.Q P.S P.G fr
      (Fin.addCases (B.opposedSites i j) (fun _ : Fin 1=>B.D d))
      (joinVectors (B.opposedProbes i j (P.cov j).pk.val) (fun _ : Fin 1=>v (B.D d)))
  σ : Nat→Nat
  ss : StrictSteps σ
  compact : HistoricalCompactOn act P.W0 ω v σ

set_option maxHeartbeats 1400000 in
theorem RankThreeOpposedTwoGuardPacket.head_after_one_guard_packet {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistory H)
    (d : Fin B.b) (qd : dot (P.cov j).pk.val (v (B.D d))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (wz : R0.Ω=0)
    (c : R) (cp : 0<c) (cx : R0.x=(fun a=> -(c*v (B.D d) a))) :
    Nonempty (RankThreeHeadAfterOneGuardPacket R0 d) := by
  let ρ := fun t=>R0.σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let A := B.opposedSites i j
  let D := fun _ : Fin 1=>B.D d
  let M : Fin (((B.k i+1)+(B.k j+1))+1)→CentroidBlock m := Fin.addCases A D
  have sep a : B.D d≠A a := Fin.addCases (motive:=fun a=>B.D d≠A a)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.da d j a) a
  have MI : Function.Injective M := fin_join_injective_disjoint A D H.inj (fun _ _ _=>Subsingleton.elim _ _)
    (fun a _=>Ne.symm (sep a))
  have mg a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>by simpa only [M,Fin.addCases_left] using H.mem a)
    (fun _=>by simpa only [M,Fin.addCases_right,D] using B.dm d) a
  have anti : R0.x=(fun a=> -(coordinates (fun u : Fin 1=>v (D u)) (fun _=>c) a)) := by
    rw [cx]
    funext a
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,D]
  obtain ⟨act⟩ := R0.head_absorbs_supported_guards_stage (b:=1) oldG (fun _=>d)
    (fun _ _ _=>Subsingleton.elim _ _) (by omega) (fun _=>qd) K0 sp wz (fun _=>c) (fun _=>cp) anti
  obtain ⟨σ,ss,⟨Q⟩⟩ := act.compactOn_some (fun a b=>Lρ _ _ (P.WL a b)) mg MI (fun t=>sp (ρ t)) ω v
    (fun D h=>Lρ _ _ (P.iw D h)) (fun D h j=>Lρ _ _ (P.iv D h j))
  exact ⟨⟨act,σ,ss,Q⟩⟩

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
