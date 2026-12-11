import AWGNPreparedGuardSponsorRay
import AWGNFourteenthSomeGuardsRetainedAbsorbsLast
import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven
import AWGNFourteenthLastDisjointTerminalSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 37000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_retained_absorbs_last_after_three_history {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H0 : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (g g₂ l : Fin B.b) (ij : i≠j)
    (dl : ∀ k,d k≠l) (gl' : g≠l) (gl₂ : g₂≠l)
    (dort : ∀ k,dot (v (B.D (d k))) (v (B.D l))=0)
    (gort : dot (v (B.D g)) (v (B.D l))=0) (gort₂ : dot (v (B.D g₂)) (v (B.D l))=0)
    (rank : B.k i+B.k j=2) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (χ : Nat→Nat) (_cs : StrictSteps χ) (O : HistoricalCompactOn H0.stage P.W0 ω v χ)
    (oz : O.weight=0) (r' : R) (rp' : 0<r') (anti : ∀ u,O.val u+r'*v (B.D g) u=0)
    (J0 : Nat)
    (H₁ : LowSomeGuardsInitialActivationSevenResidual B i j (Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g)) P y)
    (time₁ : ∀ t,H₁.stage.σ t=H0.stage.σ (χ (t+J0)))
    (χ₂ : Nat→Nat) (cs₂ : StrictSteps χ₂) (O₂ : HistoricalCompactOn H₁.stage P.W0 ω v χ₂)
    (oz₂ : O₂.weight=0) (r₂ : R) (rp₂ : 0<r₂) (anti₂ : ∀ u,O₂.val u+r₂*v (B.D g₂) u=0)
    (J₂ : Nat)
    (H : LowSomeGuardsInitialActivationSevenResidual B i j
      (Fin.addCases (motive:=fun _=>Fin B.b) (Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g)) (fun _ : Fin 1=>g₂)) P y)
    (time₂ : ∀ t,H.stage.σ t=H₁.stage.σ (χ₂ (t+J₂)))
    (c : R) (cp : 0<c) (relB : ∀ u,(P.cov j).pk.val u+c*v (B.D l) u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let d₁ : Fin 2→Fin B.b := Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g)
  let ds : Fin 3→Fin B.b := Fin.addCases (motive:=fun _=>Fin B.b) d₁ (fun _ : Fin 1=>g₂)
  have d₁sep k : d₁ k≠l := Fin.addCases (m:=1) (n:=1) (motive:=fun k=>d₁ k≠l)
    (fun k=>by simpa only [d₁,Fin.addCases_left] using dl k)
    (fun _=>by simpa only [d₁,Fin.addCases_right] using gl') k
  have d₁Or k : dot (v (B.D (d₁ k))) (v (B.D l))=0 :=
    Fin.addCases (m:=1) (n:=1) (motive:=fun k=>dot (v (B.D (d₁ k))) (v (B.D l))=0)
      (fun k=>by simpa only [d₁,Fin.addCases_left] using dort k)
      (fun _=>by simpa only [d₁,Fin.addCases_right] using gort) k
  have dsep k : ds k≠l := Fin.addCases (m:=2) (n:=1) (motive:=fun k=>ds k≠l)
    (fun k=>by simpa only [ds,Fin.addCases_left] using d₁sep k)
    (fun _=>by simpa only [ds,Fin.addCases_right] using gl₂) k
  have cross k : dot (v (B.D (ds k))) (v (B.D l))=0 :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun k=>dot (v (B.D (ds k))) (v (B.D l))=0)
      (fun k=>by simpa only [ds,Fin.addCases_left] using d₁Or k)
      (fun _=>by simpa only [ds,Fin.addCases_right] using gort₂) k
  let P' := P.rebase H.stage.σ H.stage.ss
  have jl : (P'.cov j).pk.weight=0 := jz
  have relB' u : (P'.cov j).pk.val u+c*v (B.D l) u=0 := relB u
  obtain ⟨J⟩ := B.low_one_guard_initial_activation j i (Ne.symm ij) l P' jl c cp relB' K0
    (fun t=>sp (H.stage.σ t)) y (fun i j=>limit_along_strict_steps _ _ (yl i j) H.stage.σ H.stage.ss)
  let L := H.stage.alongSixResidual J.stage.σ J.stage.ss
  let R' := J.stage.unbaseSixResidual (fr:=P.frame) H.stage.σ H.stage.ss
  obtain ⟨σ,ss,⟨X⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail L R' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  let A := B.activatesSomeSites i ds
  let C := B.activatesOneSites j l
  let E := B.activatesSomeProbes i ds
  let F := B.activatesOneProbes j l
  let EF := joinVectors E F
  let x := X.val
  let q := Y.val
  have dis a b : C a≠A b := Fin.addCases (motive:=fun a=>C a≠A b)
    (fun a=>by simpa only [A,ds,C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using H.jdis a b)
    (fun _=>by simpa only [A,ds,C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using H.ddis l dsep b) a
  have gl a : B.D l≠A a := H.ddis l dsep a
  have gd k a : B.D (ds k)≠C a := Fin.addCases (motive:=fun a=>B.D (ds k)≠C a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da (ds k) j a)
    (fun _=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using
      (show B.D (ds k)≠B.D l from fun eq=>dsep k (B.di eq))) a
  have probeOr a b : dot (E a) (F b)=0 := by
    refine Fin.addCases (motive:=fun b=>dot (E a) (F b)=0) ?_ ?_ b
    · intro b
      simpa only [E,ds,F,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using H.pTail a b.succ
    · intro _
      simpa only [E,ds,F,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using H.pD l dsep a cross
  have xd a : dot (F a) x=0 := historical_compact_orthogonal_opposed_guardSevenResidual B P A E L σ ss X j l H.jdis gl jz c cp relB sp a
  let ρ := fun t=>R'.σ (σ t)
  let ξ₂ := fun t=>J.stage.σ (σ t)+J₂
  have xs₂ : StrictSteps ξ₂ := fun t=>Nat.add_lt_add_right
    (strict_steps_compose_sequences J.stage.σ σ J.stage.ss ss t) J₂
  let ξ₁ := fun t=>χ₂ (ξ₂ t)+J0
  have xs₁ : StrictSteps ξ₁ := fun t=>Nat.add_lt_add_right (strict_steps_compose_sequences χ₂ ξ₂ cs₂ xs₂ t) J0
  have se₂ t : ρ t=H₁.stage.σ (χ₂ (ξ₂ t)) := time₂ (J.stage.σ (σ t))
  have se₁ t : ρ t=H0.stage.σ (χ (ξ₁ t)) := (se₂ t).trans (time₁ (χ₂ (ξ₂ t)))
  have dsj a b : B.A i a≠C b := J.jdis a b
  have gd₁ u a : B.D (d₁ u)≠C a := by simpa only [ds,Fin.addCases_left] using gd (Fin.castAdd 1 u) a
  have gd₀ u a : B.D (d u)≠C a := by simpa only [d₁,Fin.addCases_left] using gd₁ (Fin.castAdd 1 u) a
  have gdg a : B.D g≠C a := by simpa only [d₁,Fin.addCases_right] using gd₁ (Fin.natAdd 1 (0:Fin 1)) a
  have gdg₂ a : B.D g₂≠C a := by simpa only [ds,Fin.addCases_right] using gd (Fin.natAdd 2 (0:Fin 1)) a
  have oldOrth := historical_compact_orthogonal_opposed_guard_family_seven B P C F R' σ ss Y i d dsj gd₀ iz r rp relA sp
  have hd k : dot (v (B.D (d k))) q=0 := by
    simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using oldOrth (Fin.natAdd (B.k i) k)
  have sponsor {z : Nat} (d₀ : Fin z→Fin B.b)
      (S₀ : LowSomeGuardsInitialActivationSevenResidual B i j d₀ P y) (χ₀ : Nat→Nat)
      (O₀ : HistoricalCompactOn S₀.stage P.W0 ω v χ₀) (oz₀ : O₀.weight=0)
      (g₀ : Fin B.b) (r₀ : R) (rp₀ : 0<r₀) (anti₀ : ∀ u,O₀.val u+r₀*v (B.D g₀) u=0)
      (ξ : Nat→Nat) (xss : StrictSteps ξ) (se : ∀ t,ρ t=S₀.stage.σ (χ₀ (ξ t)))
      (gd₀ : ∀ u a,B.D (d₀ u)≠C a) (gs : ∀ a,B.D g₀≠C a) :
      dot (v (B.D g₀)) q=0 := by
    let τ := fun t=>S₀.stage.σ (χ₀ t)
    let Ω := fun t=>compactSiteWeight (fun _ : Fin 1=>orthogonalResidual (fun k=>P.W (τ t) (O₀.block.p k))
      (O₀.block.hp t) (coordinates (fun k=>Z (τ t) (B.activatesSomeSites i d₀ k)) (S₀.stage.θ (χ₀ t)))) 0
    have ant : O₀.val=(fun u=> -(r₀*v (B.D g₀) u)) := by funext u;have E:=anti₀ u;grind only
    let Sp := HistoricalGuardSponsor.ofPreparedRay O₀.block S₀.mem (fun t k=>le_of_lt (S₀.stage.tp (χ₀ t) k))
      (fun t=>S₀.stage.tm (χ₀ t)) Ω (fun _=>le_of_lt (compact_weight_positive _ _)) (oz₀ ▸ O₀.limW)
      (v (B.D g₀)) r₀ rp₀ O₀.val ant O₀.limV
    have dis0 k b : B.activatesSomeSites i d₀ k≠C b := Fin.addCases (motive:=fun k=>B.activatesSomeSites i d₀ k≠C b)
      (fun k=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using dsj k b)
      (fun u=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using gd₀ u b) k
    have seq : (fun t=>τ (ξ t))=ρ := funext (fun t=>(se t).symm)
    have S : ∃ So : HistoricalGuardSponsor (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o (fun D=>D∈base)
       (fun t=>s (ρ t)) K P.S (v (B.D g₀)),∀ a b,So.atoms a≠C b := by
      rw [←seq]
      exact ⟨Sp.along ξ xss,dis0⟩
    obtain ⟨So,Sdis⟩ := S
    exact Y.noReturnFromSponsor sp _ So Sdis (Y.polar _ (B.dm g₀) gs (B.dz g₀))
  have hg : dot (v (B.D g)) q=0 := sponsor d H0 χ O oz g r' rp' anti ξ₁ xs₁ se₁ gd₀ gdg
  have hg₂ : dot (v (B.D g₂)) q=0 := sponsor d₁ H₁ χ₂ O₂ oz₂ g₂ r₂ rp₂ anti₂ ξ₂ xs₂ se₂ gd₁ gdg₂
  have hd₁ u : dot (v (B.D (d₁ u))) q=0 := Fin.addCases (m:=1) (n:=1) (motive:=fun u=>dot (v (B.D (d₁ u))) q=0)
    (fun u=>by simpa only [d₁,Fin.addCases_left] using hd u)
    (fun _=>by simpa only [d₁,Fin.addCases_right] using hg) u
  have qi a : dot (v (B.A i a)) q=0 :=
    Y.orthogonalPositiveCore _ (B.am i) (B.az i) dsj (B.l i) (B.lp i) (B.lz i) a
  have yd a : dot (E a) q=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) q=0)
      (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using qi a.succ)
      (fun a=>by
        simp only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right]
        exact Fin.addCases (m:=2) (n:=1) (motive:=fun a=>dot (v (B.D (ds a))) q=0)
          (fun a=>by simpa only [ds,Fin.addCases_left] using hd₁ a)
          (fun _=>by simpa only [ds,Fin.addCases_right] using hg₂) a) a
  have efI : CoordinateIndependent EF := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd J.pInd probeOr
  have efW u a : dot (P.W0 u) (EF a)=0 :=
    Fin.addCases (motive:=fun a=>dot (P.W0 u) (EF a)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pW u a)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right,F,P',FourteenthVariableSimplexFrameSevenResidual.rebase] using J.pW u a) a
  have efy a b : dot (EF a) (y b)=0 :=
    Fin.addCases (motive:=fun a=>dot (EF a) (y b)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pY a b)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using J.pY a b) a
  have efx a : dot (EF a) x=0 := Fin.addCases (motive:=fun a=>dot (EF a) x=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using X.orthE a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using xd a) a
  have efq a : dot (EF a) q=0 := Fin.addCases (motive:=fun a=>dot (EF a) q=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using yd a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have dim : (B.k i+3)+(B.k j+1)=6 := by omega
  have time t : R'.σ t=L.σ t := rfl
  let PB : HistoricalCompactOn (R'.withExactScheduleSix L.σ time) P.W0 ω v σ := Y
  exact aligned_two_history_arbitrary_arity_no_spare_line_terminal_seven L R' time σ ss X PB (by omega) (by omega) H.mem J.mem H.inj J.inj
    dis B.F B.fm B.fi H.fdis J.fdis y yl dim efI efW efx efq efy P.WL sp P.iw P.iv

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
