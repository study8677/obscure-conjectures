import AWGNPreparedGuardSponsorRay
import AWGNAlignedTwoHistoricalSpareCompleteSevenHeightEight
import AWGNPhysicalCompactTraceSponsor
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
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_repeated_family_retained_one_and_spare {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H0 : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (g l : Fin B.b) (ij : i≠j)
    (dl : ∀ k,d k≠l) (gl' : g≠l)
    (dort : ∀ k,dot (v (B.D (d k))) (v (B.D l))=0)
    (gort : dot (v (B.D g)) (v (B.D l))=0)
    (rank : B.k i+B.k j=2) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (χ : Nat→Nat) (cs : StrictSteps χ) (O : HistoricalCompactOn H0.stage P.W0 ω v χ)
    (oz : O.weight=0) (r' : R) (rp' : 0<r') (anti : ∀ u,O.val u+r'*v (B.D g) u=0)
    (J0 : Nat)
    (H : LowSomeGuardsInitialActivationSevenResidual B i j (Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g)) P y)
    (timeH : ∀ t,H.stage.σ t=H0.stage.σ (χ (t+J0)))
    (c : R) (cp : 0<c) (relB : ∀ u,(P.cov j).pk.val u+c*v (B.D l) u=0)
    (gY : ∀ u,dot (v (B.D l)) (y u)=0)
    (k : Fin B.b) (dk : ∀ u,d u≠k) (gk : g≠k) (lk : l≠k)
    (dkOr : ∀ u,dot (v (B.D (d u))) (v (B.D k))=0)
    (gkOr : dot (v (B.D g)) (v (B.D k))=0)
    (lkOr : dot (v (B.D l)) (v (B.D k))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let ds : Fin 2→Fin B.b := Fin.addCases (m:=1) (n:=1) (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g)
  have dsep k : ds k≠l := Fin.addCases (m:=1) (n:=1) (motive:=fun k=>ds k≠l)
    (fun k=>by simpa only [ds,Fin.addCases_left] using dl k)
    (fun _=>by simpa only [ds,Fin.addCases_right] using gl') k
  have cross k : dot (v (B.D (ds k))) (v (B.D l))=0 :=
    Fin.addCases (m:=1) (n:=1) (motive:=fun k=>dot (v (B.D (ds k))) (v (B.D l))=0)
      (fun k=>by simpa only [ds,Fin.addCases_left] using dort k)
      (fun _=>by simpa only [ds,Fin.addCases_right] using gort) k
  let l₁ : Fin 1→Fin B.b := fun _=>l
  let w₁ : Fin 1→R := fun _=>c
  let P' := P.rebase H.stage.σ H.stage.ss
  have jl : (P'.cov j).pk.weight=0 := jz
  have relB' : (P'.cov j).pk.val=(fun a=> -(coordinates (fun k=>v (B.D (l₁ k))) w₁ a)) := by
    funext a
    have h := relB a
    simp only [coordinates,l₁,w₁,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (P.cov j).pk.val a= -(c*v (B.D l) a)
    grind only
  have ga : dot (v (B.D l)) (P.cov i).pk.val=0 := by
    have relA' : (P.cov i).pk.val=(fun a=>(-r 0)*v (B.D (d 0)) a) := by
      rw [relA];funext a
      simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,
        show ∀ x y : R,-(x*y)=(-x)*y by intro x y;grind only]
    rw [relA',dot_scale_right_real,dot_comm (v (B.D l)),dort 0,AwgnFieldToolkit.mul_zero]
  obtain ⟨J⟩ := B.low_some_guards_initial_activation j i (Ne.symm ij) l₁ (fun _ _ _=>Subsingleton.elim _ _) P' jl w₁
    (fun _=>cp) relB' (fun _=>ga) K0 (fun t=>sp (H.stage.σ t)) y
    (fun i j=>limit_along_strict_steps _ _ (yl i j) H.stage.σ H.stage.ss) (fun _=>gY)
  let L := H.stage.alongSixResidual J.stage.σ J.stage.ss
  let R' := J.stage.unbaseSixResidual (fr:=P.frame) H.stage.σ H.stage.ss
  obtain ⟨σ,ss,⟨X⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail L R' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  let A := B.activatesSomeSites i ds
  let C := B.activatesSomeSites j l₁
  let E := B.activatesSomeProbes i ds
  let F := B.activatesSomeProbes j l₁
  let EF := joinVectors E F
  let x := X.val
  let q := Y.val
  have dis a b : C a≠A b := Fin.addCases (motive:=fun a=>C a≠A b)
    (fun a=>by simpa only [A,ds,C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using H.jdis a b)
    (fun _=>by simpa only [A,ds,C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using H.ddis l dsep b) a
  have gl a : B.D l≠A a := H.ddis l dsep a
  have gd k a : B.D (ds k)≠C a := Fin.addCases (motive:=fun a=>B.D (ds k)≠C a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using B.da (ds k) j a)
    (fun _=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using
      (show B.D (ds k)≠B.D l from fun eq=>dsep k (B.di eq))) a
  have probeOr a b : dot (E a) (F b)=0 := by
    refine Fin.addCases (motive:=fun b=>dot (E a) (F b)=0) ?_ ?_ b
    · intro b
      simpa only [E,ds,F,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using H.pTail a b.succ
    · intro _
      simpa only [E,ds,F,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using H.pD l dsep a cross
  have xd a : dot (F a) x=0 := historical_compact_orthogonal_opposed_guardSevenResidual B P A E L σ ss X j l H.jdis gl jz c cp relB sp a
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
       (fun t=>s (ρ t)) K P.S (v (B.D g)),(∀ a b,S0.atoms a≠C b) ∧ (∀ a,S0.atoms a≠B.D k) := by
    rw [←seqEq]
    exact ⟨Sp1.along ξ xis,dis0,fun a h=>H0.ddis k dk a h.symm⟩
  obtain ⟨Sp1s,disS,noK⟩ := Ss'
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
  have dim : (B.k i+2)+(B.k j+1)=5 := by omega
  have time t : R'.σ t=L.σ t := rfl
  let PB : HistoricalCompactOn (R'.withExactScheduleSix L.σ time) P.W0 ω v σ := Y
  have sk u : ds u≠k := Fin.addCases (m:=1) (n:=1) (motive:=fun u=>ds u≠k)
    (fun u=>by simpa only [ds,Fin.addCases_left] using dk u)
    (fun _=>by simpa only [ds,Fin.addCases_right] using gk) u
  have skOr u : dot (v (B.D (ds u))) (v (B.D k))=0 := Fin.addCases (m:=1) (n:=1)
    (motive:=fun u=>dot (v (B.D (ds u))) (v (B.D k))=0)
    (fun u=>by simpa only [ds,Fin.addCases_left] using dkOr u)
    (fun _=>by simpa only [ds,Fin.addCases_right] using gkOr) u
  have efD a : dot (EF a) (v (B.D k))=0 := Fin.addCases (motive:=fun a=>dot (EF a) (v (B.D k))=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pD k sk a skOr)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using J.pD k (fun _=>lk) a (fun _=>lkOr)) a
  have nz : ∃ j,v (B.D k) j≠0 := by
    apply Classical.byContradiction
    intro no
    let w : Fin B.b→R := fun u=>if u=k then 1 else 0
    have z j : coordinates (fun u=>v (B.D u)) w j=0 := by
      unfold coordinates
      have h : (fun u=>w u*v (B.D u) j)=(fun _=>0) := by
        funext u
        by_cases e : u=k
        · subst u
          have a : v (B.D k) j=0 := Classical.byContradiction (fun h=>no ⟨j,h⟩)
          rw [a,AwgnFieldToolkit.mul_zero]
        · simp only [w,e,ite_false,AwgnFieldToolkit.zero_mul]
      rw [h,AwgnFieldProjection.finSum_zero]
    have h := B.dd w z k
    simp only [w,ite_true] at h
    grind only

  have sepA X (ha : ∀ j,X≠A j) (hk : X≠B.D k) j : X≠appendReservedOwner A (B.D k) j :=
    Fin.addCases (motive:=fun j=>X≠appendReservedOwner A (B.D k) j)
      (fun j=>by simpa only [append_reserved_owner_left] using ha j)
      (fun _=>by simpa only [append_reserved_owner_right] using hk) j
  have sepC X (ha : ∀ j,X≠C j) (hk : X≠B.D k) j : X≠appendReservedOwner C (B.D k) j :=
    Fin.addCases (motive:=fun j=>X≠appendReservedOwner C (B.D k) j)
      (fun j=>by simpa only [append_reserved_owner_left] using ha j)
      (fun _=>by simpa only [append_reserved_owner_right] using hk) j
  let SpA := HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp (v (B.D l)) c cp jz
    (funext (fun u=>by have h:=relB u;grind only))
  let SpB := HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp (v (B.D (d 0))) (r 0) (rp 0) iz
    (by rw [relA];funext u;simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero])
  refine aligned_two_historical_spare_complete_seven_height_eight (E:=E) (T:=F) L R' time σ ss X PB H.mem J.mem H.inj J.inj dis
    (B.D k) (B.dm k) (B.dz k) (H.ddis k sk) (J.ddis k (fun _=>lk)) nz B.F B.fm B.fi H.fdis J.fdis (B.df k) y yl
    K0 H.pInd J.pInd probeOr dim efI efW efx efq efD efy P.WL sp P.iw P.iv ?_ ?_
  · intro δ dss α ap am w x tr
    have sepJ a b : B.A j a≠appendReservedOwner A (B.D k) b :=
      sepA _ (H.jdis a) (Ne.symm (B.da k j a)) b
    have dlA b : B.D l≠appendReservedOwner A (B.D k) b :=
      sepA _ gl (fun h=>lk (B.di h)) b
    have ql : dot (v (B.D l)) x=0 :=
      tr.noReturnFromSponsor sp _ (SpA.along (fun t=>ρ (δ t)) (strict_steps_compose_sequences ρ δ rs dss))
        (fun a b=>sepJ a b) (tr.polar _ (B.dm l) dlA (B.dz l))
    have qJ a : dot (v (B.A j a)) x=0 :=
      tr.orthogonalPositiveCore _ (B.am j) (B.az j) sepJ (B.l j) (B.lp j) (B.lz j) a
    intro a
    refine Fin.addCases (motive:=fun a=>dot (F a) x=0) ?_ ?_ a
    · intro a;simpa only [F,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using qJ a.succ
    · intro _;simpa only [F,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using ql
  · intro δ dss α ap am w x tr
    have sepI a b : B.A i a≠appendReservedOwner C (B.D k) b :=
      sepC _ (J.jdis a) (Ne.symm (B.da k i a)) b
    have gd0 a : B.D (d 0)≠C a := by
      simpa only [ds,Fin.addCases_left] using gd (Fin.castAdd 1 (0:Fin 1)) a
    have gdg a : B.D g≠C a := by simpa only [ds,Fin.addCases_right] using gd (Fin.natAdd 1 (0:Fin 1)) a
    have dlC b : B.D (d 0)≠appendReservedOwner C (B.D k) b := sepC _ gd0 (fun h=>dk 0 (B.di h)) b
    have dgC b : B.D g≠appendReservedOwner C (B.D k) b := sepC _ gdg (fun h=>gk (B.di h)) b
    have sepS a b : Sp1s.atoms a≠appendReservedOwner C (B.D k) b :=
      sepC _ (disS a) (noK a) b
    have qd : dot (v (B.D (d 0))) x=0 :=
      tr.noReturnFromSponsor sp _ (SpB.along (fun t=>ρ (δ t)) (strict_steps_compose_sequences ρ δ rs dss))
        (fun a b=>sepI a b) (tr.polar _ (B.dm (d 0)) dlC (B.dz (d 0)))
    have qg : dot (v (B.D g)) x=0 :=
      tr.noReturnFromSponsor sp _ (Sp1s.along δ dss) sepS (tr.polar _ (B.dm g) dgC (B.dz g))
    have qI a : dot (v (B.A i a)) x=0 :=
      tr.orthogonalPositiveCore _ (B.am i) (B.az i) sepI (B.l i) (B.lp i) (B.lz i) a
    intro a
    refine Fin.addCases (motive:=fun a=>dot (E a) x=0) ?_ ?_ a
    · intro a;simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using qI a.succ
    · intro a
      simp only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right]
      refine Fin.addCases (m:=1) (n:=1) (motive:=fun a=>dot (v (B.D (ds a))) x=0) ?_ ?_ a
      · intro j
        rw [show j=0 from Subsingleton.elim _ _]
        simpa only [ds,Fin.addCases_left] using qd
      · intro _;simpa only [ds,Fin.addCases_right] using qg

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
