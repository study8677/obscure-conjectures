import AWGNFourteenthOneGuardHistoryCoverGuardTriangle
import AWGNFourteenthRankThreeGuardTripleCalibrated
import AWGNFourteenthRankThreeGuardTriangleExterior
import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_two_covers_guard_triangle {m n f h : Nat}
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
    (tri : PositiveTripleCancellation (P.cov j).pk.val (P.cov k).pk.val (v (B.D l)))
    (bas : CoordinateIndependent (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>v (B.D l))))
    (kx : dot (P.cov k).pk.val X.val=0) (gx : dot (v (B.D l)) X.val=0) :
    let E := B.activatesOneProbes i d
    (∀ a,dot (E a) (P.cov k).pk.val=0) → (∀ a,dot (E a) (v (B.D l))=0) →
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro E Ek Eg
  let ρ := fun t=>L.stage.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences L.stage.σ σ L.stage.ss ss
  let p' := P.rebase ρ rs
  let tr := fun (u : Nat→R) (v : R) (h : RealConverges u v)=>limit_along_strict_steps u v h ρ rs
  obtain ⟨poolW,poolI,mg,mi,⟨Rsub⟩⟩ := B.rank_three_guard_triple_first_calibrated p'
    j k i jk (Ne.symm ij) (Ne.symm ik) l jz kz tri bas K0 (fun t=>sp (ρ t)) y (fun a b=>tr _ _ (yl a b))
  let M := entryJoin3 (B.A j) (B.A k) (fun _ : Fin 1=>B.D l)
  let TT := joinVectors (fun a : Fin (B.k j)=>v (B.A j a.succ)) (fun a : Fin (B.k k)=>v (B.A k a.succ))
  let G : Fin (((B.k j+B.k k)+1)+1)→Fin (n+7)→R := Fin.cases (P.cov k).pk.val (Fin.cases (v (B.D l)) TT)
  let Hprobe := joinVectors G (fun a : Fin (B.k i)=>v (B.A i a.succ))
  let Rt : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M G :=
    ⟨fun t=>ρ (Rsub.σ t),strict_steps_compose_sequences ρ Rsub.σ rs Rsub.ss,Rsub.θ,Rsub.tp,Rsub.tm,
      Rsub.rate,Rsub.probe,Rsub.g,Rsub.gp,Rsub.small,Rsub.sr,Rsub.hist,Rsub.Cal,Rsub.cL,Rsub.cRoom⟩
  let υ := fun t=>σ (Rsub.σ t)
  have us : StrictSteps υ := strict_steps_compose_sequences σ Rsub.σ ss Rsub.ss
  let Lt := L.stage.along υ us
  have time t : Rt.σ t=Lt.σ t := rfl
  let R' := Rt.withExactScheduleSix Lt.σ time
  let X0 : HistoricalCompactOn Lt P.W0 ω v id :=
    ⟨X.weight,X.val,X.block.along Rsub.σ Rsub.ss,
      limit_along_strict_steps _ _ X.limW Rsub.σ Rsub.ss,
      (fun a=>limit_along_strict_steps _ _ (X.limV a) Rsub.σ Rsub.ss),
      (fun a=>limit_along_strict_steps _ _ (X.global a) Rsub.σ Rsub.ss),X.mass,X.orthW,X.orthE,X.polar⟩
  obtain ⟨δ,ds,⟨Y⟩⟩ := R'.compactOn_some P.WL mg mi sp ω v P.iw P.iv
  let X' := X0.along δ ds
  have xe : X'.val=X.val := rfl
  have Gw a b : dot (P.W0 a) (G b)=0 := by
    have h := poolW a (Fin.castAdd (B.k i) b)
    change dot (P.W0 a) (Hprobe (Fin.castAdd (B.k i) b))=0 at h
    simpa only [Hprobe,joinVectors,Fin.addCases_left] using h
  have Gi : CoordinateIndependent G := by
    have h : CoordinateIndependent Hprobe := poolI
    have q := independent_injective_owner_subframe Hprobe h (Fin.castAdd (B.k i))
      (fun _ _ he=>Fin.ext (congrArg (fun a : Fin (((B.k j+B.k k)+1)+1+B.k i)=>a.val) he))
    simpa only [Hprobe,joinVectors,Fin.addCases_left] using q
  obtain ⟨_,Gy⟩ := B.rank_three_guard_triangle_exterior P j k i (Ne.symm ij) (Ne.symm ik) l jz kz tri y yl
  have ort a b : dot (E a) (G b)=0 := by
    have tail n (in' : i≠n) a b : dot (E a) (v (B.A n b))=0 :=
      Fin.addCases (motive:=fun a=>dot (E a) (v (B.A n b))=0)
        (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i n in' a.succ b)
        (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using (dot_comm _ _).trans (B.ed n b d)) a
    refine Fin.cases (motive:=fun b=>dot (E a) (G b)=0) (Ek a) ?_ b
    refine Fin.cases (motive:=fun b=>dot (E a) (G b.succ)=0) (Eg a) ?_
    intro b
    exact Fin.addCases (motive:=fun b=>dot (E a) (TT b)=0)
      (fun b=>by simpa only [TT,joinVectors,Fin.addCases_left] using tail j ij a b.succ)
      (fun b=>by simpa only [TT,joinVectors,Fin.addCases_right] using tail k ik a b.succ) b
  have Gx b : dot (G b) X.val=0 := by
    have cj := X.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) L.jdis (B.l j) (B.lp j) (B.lz j)
    have ck := X.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) kd (B.l k) (B.lp k) (B.lz k)
    refine Fin.cases (motive:=fun b=>dot (G b) X.val=0) kx ?_ b
    refine Fin.cases (motive:=fun b=>dot (G b.succ) X.val=0) gx ?_
    intro b
    exact Fin.addCases (motive:=fun b=>dot (TT b) X.val=0)
      (fun b=>by simpa only [TT,joinVectors,Fin.addCases_left] using cj b.succ)
      (fun b=>by simpa only [TT,joinVectors,Fin.addCases_right] using ck b.succ) b
  have sep s (sj : ∀ a,s≠B.A j a) (sk : ∀ a,s≠B.A k a) (sl : s≠B.D l) a : s≠M a := by
    refine Fin.addCases (motive:=fun a=>s≠M a) ?_ ?_ a
    · intro a
      exact Fin.addCases (motive:=fun a=>s≠M (Fin.castAdd 1 a))
        (fun a=>by simpa only [M,entryJoin3_left] using sj a)
        (fun a=>by simpa only [M,entryJoin3_middle] using sk a) a
    · intro _
      simpa only [M,entryJoin3_right] using sl
  have asep a b : B.A i a≠M b := sep _ (B.dis i j ij a) (B.dis i k ik a) (Ne.symm (B.da l i a)) b
  have dsep b : B.D d≠M b := sep _ (B.da d j) (B.da d k) (fun e=>dl (B.di e)) b
  have mf a b : B.F a≠M b := sep _ (B.fa a j) (B.fa a k) (Ne.symm (B.df l a)) b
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
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ L.pInd Gi ort
  have Jw a b : dot (P.W0 a) (J b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using L.pW a b)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using Gw a b) b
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
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Gy a b) a
  exact aligned_two_history_arbitrary_arity_no_spare_line_terminal_seven Lt Rt time δ ds X' Y
    (by omega) (by omega) L.mem mg L.inj mi ma B.F B.fm B.fi L.fdis mf y yl
    (by omega) Ji Jw Jx JY Jy P.WL sp P.iw P.iv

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
