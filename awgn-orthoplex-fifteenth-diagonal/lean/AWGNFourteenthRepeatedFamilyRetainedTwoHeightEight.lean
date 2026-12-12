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
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_retained_absorbs_two_after_repeated_family {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H0 : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (g : Fin B.b) (l : Fin 2→Fin B.b) (li : Function.Injective l) (ij : i≠j)
    (dl : ∀ k a,d k≠l a) (gl' : ∀ a,g≠l a)
    (dort : ∀ k a,dot (v (B.D (d k))) (v (B.D (l a)))=0)
    (gort : ∀ a,dot (v (B.D g)) (v (B.D (l a)))=0)
    (rank : B.k i+B.k j=2) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (χ : Nat→Nat) (cs : StrictSteps χ) (O : HistoricalCompactOn H0.stage P.W0 ω v χ)
    (oz : O.weight=0) (r' : R) (rp' : 0<r') (anti : ∀ u,O.val u+r'*v (B.D g) u=0)
    (J0 : Nat)
    (H : LowSomeGuardsInitialActivationSevenResidual B i j (Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g)) P y)
    (timeH : ∀ t,H.stage.σ t=H0.stage.σ (χ (t+J0)))
    (c : Fin 2→R) (cp : ∀ k,0<c k)
    (relB : (P.cov j).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (l k))) c u)))
    (gA : ∀ k,dot (v (B.D (l k))) (P.cov i).pk.val=0)
    (gY : ∀ k u,dot (v (B.D (l k))) (y u)=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let ds : Fin 2→Fin B.b := Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g)
  have dsep k a : ds k≠l a := Fin.addCases (m:=1) (n:=1) (motive:=fun k=>ds k≠l a)
    (fun k=>by simpa only [ds,Fin.addCases_left] using dl k a)
    (fun _=>by simpa only [ds,Fin.addCases_right] using gl' a) k
  have cross k a : dot (v (B.D (ds k))) (v (B.D (l a)))=0 :=
    Fin.addCases (m:=1) (n:=1) (motive:=fun k=>dot (v (B.D (ds k))) (v (B.D (l a)))=0)
      (fun k=>by simpa only [ds,Fin.addCases_left] using dort k a)
      (fun _=>by simpa only [ds,Fin.addCases_right] using gort a) k
  let P' := P.rebase H.stage.σ H.stage.ss
  have jl : (P'.cov j).pk.weight=0 := jz
  have relB' : (P'.cov j).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (l k))) c u)) := relB
  obtain ⟨J⟩ := B.low_some_guards_initial_activation j i (Ne.symm ij) l li P' jl c cp relB' gA K0
    (fun t=>sp (H.stage.σ t)) y (fun i j=>limit_along_strict_steps _ _ (yl i j) H.stage.σ H.stage.ss) gY
  let L := H.stage.alongSixResidual J.stage.σ J.stage.ss
  let R' := J.stage.unbaseSixResidual (fr:=P.frame) H.stage.σ H.stage.ss
  obtain ⟨σ,ss,⟨X⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail L R' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  let A := B.activatesSomeSites i ds
  let C := B.activatesSomeSites j l
  let E := B.activatesSomeProbes i ds
  let F := B.activatesSomeProbes j l
  let EF := joinVectors E F
  let x := X.val
  let q := Y.val
  have dis a b : C a≠A b := Fin.addCases (motive:=fun a=>C a≠A b)
    (fun a=>by simpa only [A,ds,C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using H.jdis a b)
    (fun a=>by simpa only [A,ds,C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using H.ddis (l a) (fun u=>dsep u a) b) a
  have gl k a : B.D (l k)≠A a := H.ddis (l k) (fun u=>dsep u k) a
  have gd k a : B.D (ds k)≠C a := Fin.addCases (motive:=fun a=>B.D (ds k)≠C a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using B.da (ds k) j a)
    (fun u=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using
      (show B.D (ds k)≠B.D (l u) from fun eq=>dsep k u (B.di eq))) a
  have probeOr a b : dot (E a) (F b)=0 := by
    refine Fin.addCases (motive:=fun b=>dot (E a) (F b)=0) ?_ ?_ b
    · intro b
      simpa only [E,ds,F,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using H.pTail a b.succ
    · intro u
      simpa only [E,ds,F,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using H.pD (l u) (fun k=>dsep k u) a (fun k=>cross k u)
  have xd a : dot (F a) x=0 := historical_compact_orthogonal_opposed_guard_family_seven B P A E L σ ss X j l H.jdis gl jz c cp relB sp a
  let τ := fun t=>H0.stage.σ (χ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences H0.stage.σ χ H0.stage.ss cs
  let ρ := fun t=>R'.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences R'.σ σ R'.ss ss
  let ξ := fun t=>J.stage.σ (σ t)+J0
  have xis : StrictSteps ξ := fun t=>Nat.add_lt_add_right
    (strict_steps_compose_sequences J.stage.σ σ J.stage.ss ss t) J0
  have se t : ρ t=τ (ξ t) := timeH (J.stage.σ (σ t))
  have dsj a b : B.A i a≠C b := J.jdis a b
  have dis0 k b : B.activatesSomeSites i d k≠C b := by
    refine Fin.addCases (motive:=fun k=>B.activatesSomeSites i d k≠C b) ?_ ?_ k
    · intro k
      simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using dsj k b
    · intro u
      have h : B.D (d u)≠C b := by simpa only [ds,Fin.addCases_left] using gd (Fin.castAdd 1 u) b
      simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using h
  have oldOrth := historical_compact_orthogonal_opposed_guard_family_seven B P C F R' σ ss Y i d dsj
    (fun k a=>by simpa only [ds,Fin.addCases_left] using gd (Fin.castAdd 1 k) a) iz r rp relA sp
  let Ω := fun t=>compactSiteWeight (fun _ : Fin 1=>orthogonalResidual (fun k=>P.W (τ t) (O.block.p k))
    (O.block.hp t) (coordinates (fun k=>Z (τ t) (B.activatesSomeSites i d k)) (H0.stage.θ (χ t)))) 0
  have ant : O.val=(fun u=> -(r'*v (B.D g) u)) := by
    funext u
    have E := anti u
    grind only
  let Sp1 := HistoricalGuardSponsor.ofPreparedRay O.block H0.mem (fun t k=>le_of_lt (H0.stage.tp (χ t) k))
    (fun t=>H0.stage.tm (χ t)) Ω (fun _=>le_of_lt (compact_weight_positive _ _)) (oz ▸ O.limW)
    (v (B.D g)) r' rp' O.val ant O.limV
  have seqEq : (fun t=>τ (ξ t))=ρ := funext (fun t=>(se t).symm)
  -- Transport disjointness together with the sponsor, not by comparing the casted atom function.
  have Ss' : ∃ S0 : HistoricalGuardSponsor (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o (fun D=>D∈base)
       (fun t=>s (ρ t)) K P.S (v (B.D g)),∀ a b,S0.atoms a≠C b := by
    rw [←seqEq]
    exact ⟨Sp1.along ξ xis,dis0⟩
  obtain ⟨Sp1s,disS⟩ := Ss'
  have hd k : dot (v (B.D (d k))) q=0 := by
    simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using oldOrth (Fin.natAdd (B.k i) k)
  have hg : dot (v (B.D g)) q=0 :=
    Y.noReturnFromSponsor sp _ Sp1s disS (Y.polar _ (B.dm g)
      (fun a=>by simpa only [ds,Fin.addCases_right] using gd (Fin.natAdd 1 (0:Fin 1)) a) (B.dz g))
  have qi a : dot (v (B.A i a)) q=0 :=
    Y.orthogonalPositiveCore _ (B.am i) (B.az i) dsj (B.l i) (B.lp i) (B.lz i) a
  have yd a : dot (E a) q=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) q=0)
      (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using qi a.succ)
      (fun a=>by
        simp only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right]
        exact Fin.addCases (m:=1) (n:=1) (motive:=fun a=>dot (v (B.D (ds a))) q=0)
          (fun a=>by simpa only [ds,Fin.addCases_left] using hd a)
          (fun _=>by simpa only [ds,Fin.addCases_right] using hg) a) a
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
  have dim : (B.k i+2)+(B.k j+2)=6 := by omega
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
