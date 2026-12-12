import AWGNActivatedSimplexHeadRetunePreservesHistory
import AWGNTwelfthLowSomeGuardsInitialActivation
import AWGNTwelfthTwoGuardHistoryThreeTailLine
import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)


set_option maxHeartbeats 40000000 in
theorem LowSomeGuardsInitialActivationSixResidual.head_absorbs_some_spares_with_history_schedule {m n f h zc b : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin zc→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+6)→R}
    (H : LowSomeGuardsInitialActivationSixResidual B i j d P y) (l : Fin b→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (oz : O.weight=0) (c : Fin b→R) (cp : ∀ k,0<c k)
    (anti : O.val=(fun j=> -(coordinates (fun k=>v (B.D (l k))) c j)))
    (eY : ∀ k f,dot (v (B.D (l k))) (y f)=0)
    (eJ : ∀ k,dot (v (B.D (l k))) (P.cov j).pk.val=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) :
    let A := B.activatesSomeSites i d
    let E := B.activatesSomeProbes i d
    let D := fun k=>B.D (l k)
    let M := Fin.addCases (motive:=fun _=>CentroidBlock m) A D
    let T := joinVectors E (fun k=>v (D k))
    ∃ J : Nat,∃ stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M T,
      (∀ t,stage.σ t=H.stage.σ (σ (t+J))) ∧ (∀ a,M a∈base) ∧ Function.Injective M ∧ (∀ k a,B.F k≠M a) ∧ (∀ k a,B.A j k≠M a) ∧
      CoordinateIndependent T ∧ (∀ k a,dot (P.W0 k) (T a)=0) ∧
      (∀ a k,dot (T a) (y k)=0) ∧ (∀ a,dot (T a) (P.cov j).pk.val=0) ∧
      (∀ a k,dot (T a) (v (B.A j k))=0) ∧
      (∀ k,(∀ u,d u≠k)→(∀ u,l u≠k)→∀ a,B.D k≠M a) ∧
      (∀ k,(∀ u,d u≠k)→(∀ u,dot (v (B.D (d u))) (v (B.D k))=0)→
        (∀ u,dot (v (B.D (l u))) (v (B.D k))=0)→∀ a,dot (T a) (v (B.D k))=0) := by
  intro A E D' M T

  classical
  let x := O.val
  let D := O.block
  have mass : coordSize x=1 := by have h:=O.mass;rw [oz,AwgnFieldToolkit.zero_add] at h;exact h
  have wL := oz ▸ O.limW
  have xL := O.limV
  have xG := O.global
  let ρ := fun t=>H.stage.σ (σ t)
  let U := fun t=>coordinates (fun u=>Z (ρ t) (A u)) (H.stage.θ (σ t))
  let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
  let C1 := D'
  let V := fun k=>v (C1 k)
  let good := fun D=>D∈base
  have rs : StrictSteps ρ := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
  let Lρ := fun (u : Nat→R) (c : R) (P : RealConverges u c)=>limit_along_strict_steps u c P ρ rs
  let gD := fun t k=>compactSiteWeight (fun _ : Fin 1=>Z t (C1 k)) 0
  have gL k : RealConverges (fun t=>gD t k) 0 := B.dz (l k) ▸ P.iw _ (B.dm (l k))
  have Ee a k : dot (E a) (V k)=0 := H.pD (l k) (fun u=>dl u k) a (fun u=>cross u k)
  have xn : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun nz=>no ⟨j,nz⟩))
    rw [E] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  have VI : CoordinateIndependent V := independent_injective_owner_subframe _ B.dd l (fun _ _ h=>li h)
  have CI : Function.Injective C1 := fun _ _ h=>li (B.di h)
  have EI : CoordinateIndependent T := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd VI Ee
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have eW w k : dot (P.W0 w) (V k)=0 := geom.2.1 _ (B.dm (l k)) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (l k))) w
  have TW k a : dot (P.W0 k) (T a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 k) (T a)=0)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pW k a)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_right] using eW k a) a
  have CA k a : C1 k≠A a := H.ddis (l k) (fun u=>dl u k) a
  have Mm a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>by simpa only [M,Fin.addCases_left] using H.mem a)
    (fun k=>by simpa only [M,Fin.addCases_right] using B.dm (l k)) a
  have Mi : Function.Injective M := fin_join_injective_disjoint A C1 H.inj CI (fun a k=>Ne.symm (CA k a))
  have Mf k a : B.F k≠M a := Fin.addCases (motive:=fun a=>B.F k≠M a)
    (fun a=>by simpa only [M,Fin.addCases_left] using H.fdis k a)
    (fun a=>by simpa only [M,Fin.addCases_right] using Ne.symm (B.df (l a) k)) a
  have Mj k a : B.A j k≠M a := Fin.addCases (motive:=fun a=>B.A j k≠M a)
    (fun a=>by simpa only [M,Fin.addCases_left] using H.jdis k a)
    (fun a=>by simpa only [M,Fin.addCases_right] using Ne.symm (B.da (l a) j k)) a
  have defic k := nested_fine_macro_deficit_limit U (fun t=>Z (ρ t) (C1 k)) pr (fun t=>Z (ρ t) (C1 k))
    w (fun t=>gD (ρ t) k) K x (V k) (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>le_of_lt (compact_weight_positive _ _)) wL (Lρ _ _ (gL k)) xL
    (fun j=>Lρ _ _ (P.iv _ (B.dm (l k)) j)) (D.external_relative _ (B.dm (l k)) (CA k))
  obtain ⟨J,stage,e⟩ := activated_simplex_head_retune_preserves_history_six P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G
    K0 sp P.frame A H.mem H.inj E H.pInd H.pW H.stage σ ss w (fun _=>compact_weight_positive _ _) v ω C1
    (fun k=>B.dm (l k)) CA (fun k=>B.dz (l k)) VI CI Ee x xn c cp anti xG defic P.iw P.iv
  have pY a k : dot (T a) (y k)=0 := Fin.addCases (motive:=fun a=>dot (T a) (y k)=0)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pY a k)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_right,V] using eY a k) a
  have pJ a : dot (T a) (P.cov j).pk.val=0 := Fin.addCases (motive:=fun a=>dot (T a) (P.cov j).pk.val=0)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pJ a)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_right,V] using eJ a) a
  have pTail a k : dot (T a) (v (B.A j k))=0 := Fin.addCases (motive:=fun a=>dot (T a) (v (B.A j k))=0)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pTail a k)
    (fun a=>by simpa only [T,joinVectors,Fin.addCases_right,V,dot_comm] using B.ed j k (l a)) a

  have ddis k (dout : ∀ u,d u≠k) (lout : ∀ u,l u≠k) a : B.D k≠M a :=
    Fin.addCases (motive:=fun a=>B.D k≠M a)
      (fun j=>by simpa only [M,Fin.addCases_left] using H.ddis k dout j)
      (fun j=>by
        simp only [M,Fin.addCases_right,D']
        exact fun h=>lout j (B.di h.symm)) a
  have ort k (dout : ∀ u,d u≠k) (dorth : ∀ u,dot (v (B.D (d u))) (v (B.D k))=0)
      (lorth : ∀ u,dot (v (B.D (l u))) (v (B.D k))=0) a : dot (T a) (v (B.D k))=0 :=
    Fin.addCases (motive:=fun a=>dot (T a) (v (B.D k))=0)
      (fun j=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pD k dout j dorth)
      (fun j=>by simpa only [T,joinVectors,Fin.addCases_right,D'] using lorth j) a
  exact ⟨J,stage,e,Mm,Mi,Mf,Mj,EI,TW,pY,pJ,pTail,ddis,ort⟩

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
