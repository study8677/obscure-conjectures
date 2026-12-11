import AWGNTwelfthOpposedLoneGuardTriangleExact
import AWGNPreparedSingleMergeNoGuardsSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem RankThreeOpposedTwoGuardPacket.opposed_guard_triangle_closes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rk : (B.k i+B.k j)+B.k k=3)
    (l : Fin B.b) (qd : dot (P.cov j).pk.val (v (B.D l))=0)
    (Ωz : R0.Ω=0) (kz : (P.cov k).pk.weight=0) (tri : PositiveTripleCancellation R0.x (P.cov k).pk.val (v (B.D l)))
    (cInd : CoordinateIndependent (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>v (B.D l))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (y0 : ∀ a,y a=(fun _=>0)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) := by
  have ip := B.kpos i
  have jp := B.kpos j
  have kp := B.kpos k
  have pair : B.k k=1 := by omega
  have size : (((B.k i+B.k j)+1)+3)+0=6 := by omega
  obtain ⟨bc,mg,mi,hI,hW,τ,ts,θ,tp,tm,rate,probe⟩ :=
    R0.calibrated_opposed_guard_triangle ki kj pair l qd Ωz kz tri cInd K0 sp yl
  let A := B.opposedSites i j
  let c1 := (⟨0,B.kpos k⟩ : Fin (B.k k)).succ
  let E := B.opposedProbes i j (P.cov j).pk.val
  let Head := joinVectors E (Fin.cases (P.cov k).pk.val (Fin.cases (v (B.A k c1)) (fun _ : Fin 1=>v (B.D l))))
  let M := entryJoin3 A (fun a=>B.A k (Fin.cast bc.symm a)) (fun _ : Fin 1=>B.D l)
  let Lτ := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h τ ts
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o (fun D=>D∈base) s K P.H P.Q P.S P.G τ ts P.frame
  have fs u a : B.F u≠M a := Fin.addCases (motive:=fun a=>B.F u≠M a)
    (Fin.addCases (m:=(B.k i+1)+(B.k j+1)) (n:=2) (motive:=fun a=>B.F u≠M (Fin.castAdd 1 a))
      (fun a=>by simpa only [M,entryJoin3_left] using H.fdis u a)
      (fun a=>by simpa only [M,entryJoin3_middle] using B.fa u k (Fin.cast bc.symm a)))
    (fun _=>by simpa only [M,entryJoin3_right] using Ne.symm (B.df l u)) a
  have Ly u a : RealConverges (fun t=>Z (τ t) (B.F u) a) 0 := by
    rw [←congrFun (y0 u) a]
    exact Lτ _ _ (yl u a)
  have term := prepared_single_merge_no_guards_terminalSixResidual (d:=0) fr ω v B.F (fun _ _=>0)
    M (by omega) mg mi B.fm fs Ly Head hI hW (fun a _=>AwgnFieldProjection.dot_zero_right (Head a))
    size (fun a j=>Lτ _ _ (P.WL a j)) (fun t=>sp (τ t))
    (fun D h=>Lτ _ _ (P.iw D h)) (fun D h j=>Lτ _ _ (P.iv D h j)) θ tp tm rate probe
  rcases term with out|⟨δ,ds,score⟩
  · obtain ⟨out⟩ := out
    exact Or.inl ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ ts out.ss,
      out.a,out.A,out.apos,out.ag,out.fa,out.θ,out.tp,out.tm,
      (by simpa only [Nat.sub_zero,Nat.add_comm 1 f] using out.score)⟩⟩
  · exact Or.inr ⟨fun t=>τ (δ t),strict_steps_compose_sequences τ δ ts ds,
    (by simpa only [Nat.sub_zero,Nat.add_comm 1 f] using score)⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
