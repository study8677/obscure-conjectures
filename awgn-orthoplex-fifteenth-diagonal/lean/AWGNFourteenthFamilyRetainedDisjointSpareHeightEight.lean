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
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_family_retained_absorbs_proper_subset_last_spare_complete {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 2→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 1→Fin B.b) (li : Function.Injective l) (ij : i≠j)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j+2+1=5) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : Fin 2→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (c : Fin 1→R) (cp : ∀ k,0<c k)
    (relB : (P.cov j).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (l k))) c u)))
    (gA : ∀ k,dot (v (B.D (l k))) (P.cov i).pk.val=0)
    (gY : ∀ k u,dot (v (B.D (l k))) (y u)=0)
    (k : Fin B.b) (dk : ∀ u,d u≠k) (lk : ∀ u,l u≠k)
    (dkOr : ∀ u,dot (v (B.D (d u))) (v (B.D k))=0)
    (lkOr : ∀ u,dot (v (B.D (l u))) (v (B.D k))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let P' := P.rebase H.stage.σ H.stage.ss
  have jl : (P'.cov j).pk.weight=0 := jz
  have relB' : (P'.cov j).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (l k))) c u)) := relB
  obtain ⟨J⟩ := B.low_some_guards_initial_activation j i (Ne.symm ij) l li P' jl c cp relB' gA K0
    (fun t=>sp (H.stage.σ t)) y (fun i j=>limit_along_strict_steps _ _ (yl i j) H.stage.σ H.stage.ss) gY
  let L := H.stage.alongSixResidual J.stage.σ J.stage.ss
  let R' := J.stage.unbaseSixResidual (fr:=P.frame) H.stage.σ H.stage.ss
  obtain ⟨σ,ss,⟨X⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail L R' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  let A := B.activatesSomeSites i d
  let C := B.activatesSomeSites j l
  let E := B.activatesSomeProbes i d
  let F := B.activatesSomeProbes j l
  let EF := joinVectors E F
  let x := X.val
  let q := Y.val
  have dis a b : C a≠A b := Fin.addCases (motive:=fun a=>C a≠A b)
    (fun a=>by simpa only [C,A,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using H.jdis a b)
    (fun k=>by simpa only [C,A,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using H.ddis (l k) (fun u=>dl u k) b) a
  have gl k a : B.D (l k)≠A a := H.ddis (l k) (fun u=>dl u k) a
  have gd k a : B.D (d k)≠C a := Fin.addCases (motive:=fun a=>B.D (d k)≠C a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using B.da (d k) j a)
    (fun u=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using
      (show B.D (d k)≠B.D (l u) from fun eq=>dl k u (B.di eq))) a
  have probeOr a b : dot (E a) (F b)=0 := by
    refine Fin.addCases (motive:=fun b=>dot (E a) (F b)=0) ?_ ?_ b
    · intro b
      simpa only [F,E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using H.pTail a b.succ
    · intro k
      simpa only [F,E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using H.pD (l k) (fun u=>dl u k) a (fun u=>cross u k)
  have xd a : dot (F a) x=0 := historical_compact_orthogonal_opposed_guard_family_seven B P A E L σ ss X j l H.jdis gl jz c cp relB sp a
  have yd a : dot (E a) q=0 := historical_compact_orthogonal_opposed_guard_family_seven B P C F R' σ ss Y i d J.jdis gd iz r rp relA sp a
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
  have efD a : dot (EF a) (v (B.D k))=0 := Fin.addCases (motive:=fun a=>dot (EF a) (v (B.D k))=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pD k dk a dkOr)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using J.pD k lk a lkOr) a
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

  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  have cross_trace {a z b : Nat} {M : Fin a→CentroidBlock m} {E0 : Fin z→Fin (n+7)→R}
      (u : Fin B.q) (ds : Fin b→Fin B.b) (r : Fin b→R) (rp : ∀ k,0<r k)
      (uz : (P.cov u).pk.weight=0)
      (eq : (P.cov u).pk.val=(fun j=> -(coordinates (fun k=>v (B.D (ds k))) r j)))
      (sep : ∀ i j,B.A u i≠M j) (gs : ∀ k j,B.D (ds k)≠M j)
      {δ : Nat→Nat} (ss' : StrictSteps δ) {α : Nat→Fin a→R}
      (ap : ∀ t i,0≤α t i) (am : ∀ t,finSum (α t)=1) {w : R} {x : Fin (n+7)→R}
      (T : PhysicalCompactTrace P.frame M E0 P.W0 ω v (fun t=>τ (δ t)) α w x) :
      ∀ j,dot (B.activatesSomeProbes u ds j) x=0 := by
    let G := fun k=>v (B.D (ds k))
    let Q := coordinates G r
    let S0 := HistoricalGuardSponsor.ofCover (P.cov u).pk (B.am u) sp Q 1
      (by grind only) uz (by simpa only [Lean.Grind.Semiring.one_mul] using eq)
    let S1 := S0.along (fun t=>τ (δ t)) (strict_steps_compose_sequences τ δ ts ss')
    have gp k : dot (G k) x≤0 := T.polar _ (B.dm (ds k)) (gs k) (B.dz (ds k))
    have pQ : dot Q x≤0 := by
      change dot (coordinates G r) x≤0
      rw [dot_comm,AwgnFieldProjection.dot_coordinates]
      refine AwgnFieldProjection.finSum_nonpos _ (fun k=>?_)
      rw [dot_comm x]
      simpa only [AwgnFieldToolkit.mul_zero] using AwgnFieldToolkit.mul_le_mul_of_nonneg_left (gp k) (le_of_lt (rp k))
    have dQ : dot Q x=0 := T.noReturnFromSponsor sp Q S1 sep pQ
    have guard k : dot (G k) x=0 := by
      have rr : dot x (P.cov u).pk.val≤0 := by
        rw [eq]
        have E : (fun j=> -(coordinates G r j))=(fun j=>(-1:R)*Q j) := by funext j;dsimp [Q];grind only
        rw [show (fun j=> -(coordinates (fun k=>v (B.D (ds k))) r j))=(fun j=> -(coordinates G r j)) from rfl,E,
          dot_scale_right_real,dot_comm x Q,dQ,AwgnFieldToolkit.mul_zero]
        grind only
      exact polar_guard_blocks_every_positive_coordinate G r x (P.cov u).pk.val
        (fun k=>le_of_lt (rp k)) eq gp rr k (rp k)
    have raw i : dot (v (B.A u i)) x=0 := T.orthogonalPositiveCore _ (B.am u) (B.az u) sep (B.l u) (B.lp u) (B.lz u) i
    intro j
    refine Fin.addCases (motive:=fun j=>dot (B.activatesSomeProbes u ds j) x=0) ?_ ?_ j
    · intro j;simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using raw j.succ
    · intro j;simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using guard j
  have sepA X (ha : ∀ j,X≠A j) (hk : X≠B.D k) j : X≠appendReservedOwner A (B.D k) j :=
    Fin.addCases (motive:=fun j=>X≠appendReservedOwner A (B.D k) j)
      (fun j=>by simpa only [append_reserved_owner_left] using ha j)
      (fun _=>by simpa only [append_reserved_owner_right] using hk) j
  have sepC X (ha : ∀ j,X≠C j) (hk : X≠B.D k) j : X≠appendReservedOwner C (B.D k) j :=
    Fin.addCases (motive:=fun j=>X≠appendReservedOwner C (B.D k) j)
      (fun j=>by simpa only [append_reserved_owner_left] using ha j)
      (fun _=>by simpa only [append_reserved_owner_right] using hk) j
  refine aligned_two_historical_spare_complete_seven_height_eight (E:=E) (T:=F) L R' time σ ss X PB H.mem J.mem H.inj J.inj dis
    (B.D k) (B.dm k) (B.dz k) (H.ddis k dk) (J.ddis k lk) nz B.F B.fm B.fi H.fdis J.fdis (B.df k) y yl
    K0 H.pInd J.pInd probeOr dim efI efW efx efq efD efy P.WL sp P.iw P.iv ?_ ?_
  · intro δ ds α ap am w x tr
    exact cross_trace (M:=appendReservedOwner A (B.D k)) (E0:=joinVectors E (fun _ : Fin 1=>v (B.D k)))
      j l c cp jz relB (fun a=>sepA _ (H.jdis a) (Ne.symm (B.da k j a))) (fun u=>sepA _ (gl u) (fun z=>lk u (B.di z))) ds ap am tr
  · intro δ ds α ap am w x tr
    exact cross_trace (M:=appendReservedOwner C (B.D k)) (E0:=joinVectors F (fun _ : Fin 1=>v (B.D k)))
      i d r rp iz relA (fun a=>sepC _ (J.jdis a) (Ne.symm (B.da k i a))) (fun u=>sepC _ (gd u) (fun z=>dk u (B.di z))) ds ap am tr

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
