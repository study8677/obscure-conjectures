import AWGNFourteenthOneGuardTwoRetainedPairOnly
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivation
import AWGNAlignedTwoHistoricalSpareCompleteSevenHeightEight
import AWGNPhysicalTracePolarOfSponsor
import AWGNFourteenthRankThreeGuardTripleCalibrated
import AWGNFourteenthRankThreeGuardTriangleExterior
import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_two_covers_opposed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+1=2) (hj : B.k j=1) (hk : B.k k=1)
    (L : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (opp : (P.cov i).pk.val=(fun a=> -(r*v (B.D d) a)))
    (jz : (P.cov j).pk.weight=0) (kz : (P.cov k).pk.weight=0)
    (u : R) (up : 0<u)
    (opp2 : ∀ a,(P.cov j).pk.val a+u*(P.cov k).pk.val a=0)
    (kb : dot (P.cov k).pk.val (v (B.D l))=0) :
    let E := B.activatesOneProbes i d
    (∀ a,dot (E a) (P.cov k).pk.val=0) → (∀ a,dot (E a) (v (B.D l))=0) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  intro E Ek Eg
  obtain ⟨H⟩ := B.pair_opposed_initial_blend j k jk P jz kz u up opp2 K0 sp y yl
  let G := B.opposedProbes j k (P.cov k).pk.val
  let M := B.opposedSites j k
  let Rbase := H.stageAfter sp 0
  have schedule t : Rbase.σ t=t+H.J := rfl
  obtain ⟨Lt,Rt,time,X0,xe₀,_⟩ := align_historical_offset_activation L.stage Rbase H.J schedule σ ss X
  let R' := Rt.withExactScheduleSix Lt.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := R'.compactOn_some P.WL H.mem H.inj sp ω v P.iw P.iv
  let X' := X0.along δ ds
  have xe : X'.val=X.val := xe₀
  let TT := joinVectors (fun a : Fin (B.k j)=>v (B.A j a.succ)) (fun a : Fin (B.k k)=>v (B.A k a.succ))
  have ort a b : dot (E a) (G b)=0 := by
    have tail n (in' : i≠n) a b : dot (E a) (v (B.A n b))=0 :=
      Fin.addCases (motive:=fun a=>dot (E a) (v (B.A n b))=0)
        (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i n in' a.succ b)
        (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using (dot_comm _ _).trans (B.ed n b d)) a
    refine Fin.cases (motive:=fun b=>dot (E a) (G b)=0) (Ek a) ?_ b
    intro b
    exact Fin.addCases (motive:=fun b=>dot (E a) (TT b)=0)
      (fun b=>by simpa only [TT,joinVectors,Fin.addCases_left] using tail j ij a b.succ)
      (fun b=>by simpa only [TT,joinVectors,Fin.addCases_right] using tail k ik a b.succ) b
  have Gx := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L.stage σ ss X j k L.jdis kd jz kz u up opp2 sp
  have sep s (sj : ∀ a,s≠B.A j a) (sk : ∀ a,s≠B.A k a) a : s≠M a :=
    Fin.addCases (motive:=fun a=>s≠M a)
      (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using sj a)
      (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using sk a) a
  have asep a b : B.A i a≠M b := sep _ (B.dis i j ij a) (B.dis i k ik a) b
  have dsep b : B.D d≠M b := sep _ (B.da d j) (B.da d k) b
  have lsep b : B.D l≠M b := sep _ (B.da l j) (B.da l k) b
  have ma a b : M a≠B.activatesOneSites i d b := by
    refine Fin.addCases (motive:=fun b=>M a≠B.activatesOneSites i d b) ?_ ?_ b
    · intro b;simpa only [activatesOneSites,Fin.addCases_left] using Ne.symm (asep b a)
    · intro _;simpa only [activatesOneSites,Fin.addCases_right] using Ne.symm (dsep a)
  let Sc := HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp (v (B.D d)) r rp iz opp
  let τ := fun t=>Lt.σ (δ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences Lt.σ δ Lt.ss ds
  have dy : dot (v (B.D d)) Y.val=0 := Y.noReturnFromSponsor sp _ (Sc.along τ ts)
    asep (Y.polar _ (B.dm d) dsep (B.dz d))
  have ay := Y.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) asep (B.l i) (B.lp i) (B.lz i)
  have Ey a : dot (E a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (E a) Y.val=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using ay a.succ)
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using dy) a
  let J := joinVectors E G
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ L.pInd H.pInd ort
  have Jw a b : dot (P.W0 a) (J b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using L.pW a b)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using H.pW a b) b
  have Jx a : dot (J a) X'.val=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,xe] using X.orthE a)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,xe] using Gx a) a
  have JY a : dot (J a) Y.val=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using Ey a)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have Jy a b : dot (J a) (y b)=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using L.pY a b)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using H.pY a b) a
  have gD a : dot (G a) (v (B.D l))=0 :=
    Fin.cases (motive:=fun a=>dot (G a) (v (B.D l))=0) kb
      (fun a=>Fin.addCases (motive:=fun a=>dot (G a.succ) (v (B.D l))=0)
        (fun a=>by simpa only [G,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed j a.succ l)
        (fun a=>by simpa only [G,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed k a.succ l) a) a
  have jD a : dot (J a) (v (B.D l))=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) (v (B.D l))=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using Eg a)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using gD a) a
  have ls a : B.D l≠B.activatesOneSites i d a :=
    Fin.addCases (motive:=fun a=>B.D l≠B.activatesOneSites i d a)
      (fun a=>by simpa only [activatesOneSites,Fin.addCases_left] using B.da l i a)
      (fun _=>by simpa only [activatesOneSites,Fin.addCases_right] using fun e=>dl (B.di e.symm)) a
  have dn : ∃ a,v (B.D l) a≠0 := by
    apply Classical.byContradiction
    intro no
    have z : v (B.D l)=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
    have ind : CoordinateIndependent (fun _ : Fin 1=>v (B.D l)) :=
      independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>l) (fun _ _ _=>Subsingleton.elim _ _)
    rw [z] at ind
    have C := ind (fun _=>1) (fun j=>by simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  let q := (P.cov k).pk.val
  have eqj : (P.cov j).pk.val=(fun a=> -(u*q a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (opp2 a))
  have eqk : (P.cov k).pk.val=(fun a=> -((1:R)*(-q a))) := by funext a;dsimp [q];grind only
  let SA := HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp q u up jz eqj
  let SB := HistoricalGuardSponsor.ofCover (P.cov k).pk (B.am k) sp (fun a=> -q a) 1 (by grind only) kz eqk
  refine aligned_two_historical_spare_complete_seven_height_eight Lt Rt time δ ds X' Y L.mem H.mem L.inj H.inj ma
    (B.D l) (B.dm l) (B.dz l) ls lsep dn B.F B.fm B.fi L.fdis H.fdis (B.df l) y yl
    K0 L.pInd H.pInd ort (by omega) Ji Jw Jx JY jD Jy P.WL sp P.iw P.iv ?_ ?_
  · intro θ θs α ap am w x trace
    let τ' := fun t=>Lt.σ (δ (θ t))
    have ts' : StrictSteps τ' := strict_steps_compose_sequences _ _ Lt.ss (strict_steps_compose_sequences δ θ ds θs)
    have apart m' (md : ∀ a b,B.A m' a≠B.activatesOneSites i d b) a b :
        B.A m' a≠appendReservedOwner (B.activatesOneSites i d) (B.D l) b :=
      Fin.addCases (motive:=fun b=>B.A m' a≠appendReservedOwner (B.activatesOneSites i d) (B.D l) b)
        (fun b=>by simpa only [append_reserved_owner_left] using md a b)
        (fun _=>by simpa only [append_reserved_owner_right] using Ne.symm (B.da l m' a)) b
    have aj := apart j L.jdis
    have ak := apart k kd
    have pq := trace.polarOfDisjointCompactSponsor ap am sp q (SB.along τ' ts') ak
    have zq := trace.noReturnFromSponsor sp q (SA.along τ' ts') aj pq
    have tj := trace.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) aj (B.l j) (B.lp j) (B.lz j)
    have tk := trace.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) ak (B.l k) (B.lp k) (B.lz k)
    intro a
    refine Fin.cases (motive:=fun a=>dot (G a) x=0) zq ?_ a
    intro a
    exact Fin.addCases (motive:=fun a=>dot (G a.succ) x=0)
      (fun a=>by simpa only [G,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using tj a.succ)
      (fun a=>by simpa only [G,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using tk a.succ) a
  · intro θ θs α _ _ w x trace
    let τ' := fun t=>Lt.σ (δ (θ t))
    have ts' : StrictSteps τ' := strict_steps_compose_sequences _ _ Lt.ss (strict_steps_compose_sequences δ θ ds θs)
    have as' a b : B.A i a≠appendReservedOwner M (B.D l) b :=
      Fin.addCases (motive:=fun b=>B.A i a≠appendReservedOwner M (B.D l) b)
        (fun b=>by simpa only [append_reserved_owner_left] using asep a b)
        (fun _=>by simpa only [append_reserved_owner_right] using Ne.symm (B.da l i a)) b
    have ds' b : B.D d≠appendReservedOwner M (B.D l) b :=
      Fin.addCases (motive:=fun b=>B.D d≠appendReservedOwner M (B.D l) b)
        (fun b=>by simpa only [append_reserved_owner_left] using dsep b)
        (fun _=>by simpa only [append_reserved_owner_right] using fun e=>dl (B.di e)) b
    have zg := trace.noReturnFromSponsor sp (v (B.D d)) (Sc.along τ' ts') as'
      (trace.polar _ (B.dm d) ds' (B.dz d))
    have ti := trace.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) as' (B.l i) (B.lp i) (B.lz i)
    intro a
    exact Fin.addCases (motive:=fun a=>dot (E a) x=0)
      (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using ti a.succ)
      (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using zg) a

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
