import AWGNAlignedDisjointSampledHistoryZeroHeadFullSpan
import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_and_disjoint_selected_guard_full_span {m n f h a e b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (ij : i≠j) (G : Fin b→Fin B.b) (Gi : Function.Injective G)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e+(B.k i+b)=7)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ap : 0<a) (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (id0 : ∀ u a,B.A i u≠A a) (gd : ∀ g a,B.D (G g)≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (eir : ∀ a b,dot (E a) (v (B.A i b))=0)
    (egr : ∀ a g,dot (E a) (v (B.D (G g)))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.val=(fun _=>0)) (yz : ∀ a,y a=(fun _=>0))
    (iz : (P.cov i).pk.weight=0) (r : Fin b→R) (rp : ∀ a,0<r a)
    (anti : (P.cov i).pk.val=(fun j=> -(coordinates (fun a=>v (B.D (G a))) r j)))
    (guardJ : ∀ a,dot (v (B.D (G a))) (P.cov j).pk.val=0)
    (cross : ∀ L' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesSomeSites i G) (B.activatesSomeProbes i G),
      ∀ (δ : Nat→Nat), StrictSteps δ → ∀ Y : HistoricalCompactOn L' P.W0 ω v δ,
      ∀ a,dot (E a) Y.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Ps := P.rebase τ ts
  have ly a b : RealConverges (fun t=>Z (τ t) (B.F a) b) (y a b) :=
    limit_along_strict_steps _ _ (yl a b) τ ts
  obtain ⟨H⟩ := B.low_some_guards_initial_activation i j ij G Gi Ps iz r rp anti guardJ K0
    (fun t=>sp (τ t)) y ly (fun a b=>by rw [yz]; exact AwgnFieldProjection.dot_zero_right _)
  let M := B.activatesSomeSites i G
  let D := B.activatesSomeProbes i G
  have ba a b : M a≠A b := Fin.addCases (motive:=fun a=>M a≠A b)
    (fun a=>by simpa only [M,activatesSomeSites,Fin.addCases_left] using id0 a b)
    (fun a=>by simpa only [M,activatesSomeSites,Fin.addCases_right] using gd a b) a
  have ed a b : dot (E a) (D b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (D b)=0)
    (fun b=>by simpa only [D,activatesSomeProbes,joinVectors,Fin.addCases_left] using eir a b.succ)
    (fun b=>by simpa only [D,activatesSomeProbes,joinVectors,Fin.addCases_right] using egr a b) b
  exact aligned_disjoint_sampled_history_zero_head_full_span L σ ss X xz H.stage ap (by omega)
    ag ai H.mem H.inj ba B.F B.fm B.fi fd H.fdis y yl rank ei ew
    (fun a b=>by rw [yz];exact AwgnFieldProjection.dot_zero_right _) H.pInd H.pW H.pY ed
    cross P.WL sp P.iw P.iv

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unapproved axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
