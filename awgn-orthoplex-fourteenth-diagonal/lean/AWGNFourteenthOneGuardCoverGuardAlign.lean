import AWGNFourteenthOneGuardHistoryGuardOpposed
import AWGNAlignedTwoHistoriesOneCoverPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_cover_guard_align {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (z : Fin B.q) (L : LowOneGuardInitialActivationSevenResidual B i z d P y)
    (jdis : ∀ u a,B.A j u≠B.activatesOneSites i d a)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (initial : (P.cov i).pk.val=(fun a=> -(r*v (B.D d) a)))
    (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (second : (P.cov j).pk.val=(fun a=> -(u*v (B.D l) a))) :
    let ρ := fun t=>L.stage.σ (σ t)
    let rs := strict_steps_compose_sequences L.stage.σ σ L.stage.ss ss
    let ps := P.rebase ρ rs
    let act := L.stage.exactSample σ ss
    let xp := X.exactSample ss
    ∃ H : LowOneGuardInitialActivationSevenResidual B j k l ps y,
    ∃ δ : Nat→Nat,∃ _ds : StrictSteps δ,
    ∃ Y : HistoricalCompactOn H.stage ps.W0 ω v δ,
      let η := fun t=>H.stage.σ (δ t)
      ∃ _es : StrictSteps η,
      ∃ xl : HistoricalCompactOn act ps.W0 ω v η,
      xl.val=X.val ∧ xl.weight=X.weight ∧
      (∀ a,dot (B.activatesOneProbes i d a) Y.val=0) ∧
      (∀ a,dot (B.activatesOneProbes j l a) xp.val=0) := by
  intro ρ rs ps act xp
  let zs := fun t=>Z (ρ t)
  let Ss := fun t=>s (ρ t)
  have spp t : 0<Ss t := sp (ρ t)
  have yL a b : RealConverges (fun t=>zs t (B.F a) b) (y a b) := limit_along_strict_steps _ _ (yl a b) ρ rs
  have eq a : (ps.cov j).pk.val a+u*v (B.D l) a=0 := by have H:=congrFun second a;change (ps.cov j).pk.val a= -(u*v (B.D l) a) at H;grind only
  obtain ⟨H⟩ := B.low_one_guard_initial_activation j k jk l ps jz u up eq K0 spp y yL
  obtain ⟨δ,ds,⟨Y⟩⟩ := H.stage.compactOn_some ps.WL H.mem H.inj spp ω v ps.iw ps.iv
  let η := fun t=>H.stage.σ (δ t)
  have es : StrictSteps η := strict_steps_compose_sequences H.stage.σ δ H.stage.ss ds
  let xl := xp.along η es
  refine ⟨H,δ,ds,Y,es,xl,rfl,rfl,?_,?_⟩
  · let M := B.activatesOneSites j l
    have ad a b : B.A i a≠M b := Fin.addCases (motive:=fun b=>B.A i a≠M b)
      (fun b=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.dis i j ij a b)
      (fun _=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da l i a)) b
    have gd b : B.D d≠M b := Fin.addCases (motive:=fun b=>B.D d≠M b)
      (fun b=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da d j b)
      (fun _=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using fun e=>dl (B.di e)) b
    let S0 := HistoricalGuardSponsor.ofCover (ps.cov i).pk (B.am i) spp (v (B.D d)) r rp iz initial
    have a0 := Y.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) ad (B.l i) (B.lp i) (B.lz i)
    have d0 := Y.noReturnFromSponsor spp (v (B.D d)) (S0.along η es) ad (Y.polar _ (B.dm d) gd (B.dz d))
    intro a
    exact Fin.addCases (motive:=fun a=>dot (B.activatesOneProbes i d a) Y.val=0)
      (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using a0 a.succ)
      (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using d0) a
  · have gl a : B.D l≠B.activatesOneSites i d a := Fin.addCases
      (motive:=fun a=>B.D l≠B.activatesOneSites i d a)
      (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l i a)
      (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using fun e=>dl (B.di e.symm)) a
    let S1 := HistoricalGuardSponsor.ofCover (ps.cov j).pk (B.am j) spp (v (B.D l)) u up jz second
    have j0 := xp.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) jdis (B.l j) (B.lp j) (B.lz j)
    have l0 := xp.noReturnFromSponsor spp (v (B.D l)) S1 jdis (xp.polar _ (B.dm l) gl (B.dz l))
    intro a
    exact Fin.addCases (motive:=fun a=>dot (B.activatesOneProbes j l a) xp.val=0)
      (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using j0 a.succ)
      (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using l0) a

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
